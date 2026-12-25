#!/usr/bin/env python3
"""Exact resumable branch decomposition of residual row 28 (alpha_1=1, p_2=8).

Row 28 has alpha_1=1, so level-1 choose selects exactly one candidate
r in {1,...,rstar}; the search tree decomposes into rstar independent
branches.  build/search_q4_branch runs one branch; this driver saves each
completed branch atomically and, when all rstar branches are complete,
reassembles the canonical single-row log search_residual/rows/row_028.log.
Branch decomposition exactness is checked on completed rows 5,12,22 and
control rows 357 / random 6 (exact node/leaf/valid/found sums).
"""
import argparse, concurrent.futures, json, os, re, subprocess, sys, time, threading

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, 'build', 'search_q4_branch')
INP = os.path.join(HERE, 'data', 'q4_L40_width_feasible.txt')
BDIR = os.path.join(HERE, 'search_residual', 'row28_branches')
ROWDIR = os.path.join(HERE, 'search_residual', 'rows')
ROW = 28

def row_params():
    for i, ln in enumerate(open(INP)):
        if i == ROW:
            v = list(map(int, ln.split()))
            return v

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--budget-sec', type=int, default=1140)
    ap.add_argument('--branch-timeout', type=int, default=1100)
    args = ap.parse_args()
    os.makedirs(BDIR, exist_ok=True)
    v = row_params()
    m = v[11]; rho = v[13]; rstar = m - 1 - rho
    print(f'ROW28 params m={m} rho={rho} rstar={rstar} alpha={v[1:4]} p={v[4:6]}', flush=True)
    # load existing branch results
    def load_existing():
        res = {}
        for r in range(1, rstar + 1):
            p = os.path.join(BDIR, f'branch_{r:02d}.json')
            if os.path.exists(p):
                rec = json.load(open(p))
                if rec.get('row') != ROW or rec.get('r') != r or rec.get('rstar') != rstar:
                    raise SystemExit(f'bad branch record {p}')
                res[r] = rec
        return res
    existing = load_existing()
    todo = [r for r in range(1, rstar + 1) if r not in existing]
    print(f'BRANCH_START existing={len(existing)} todo={len(todo)} budget={args.budget_sec}s', flush=True)
    deadline = time.time() + args.budget_sec
    lock = threading.Lock()

    def run_one(r):
        rem = deadline - time.time()
        if rem <= 1.0:
            return (r, 'skipped', None)
        tmo = min(args.branch_timeout, max(1.0, rem))
        t0 = time.time()
        try:
            p = subprocess.run([BIN, '4', '1', str(ROW), str(r), INP],
                               capture_output=True, text=True, timeout=tmo)
        except subprocess.TimeoutExpired:
            with lock:
                print(f'BRANCH_TIMEOUT r={r} limit={tmo:.1f}s', flush=True)
            return (r, 'timeout', None)
        dt = time.time() - t0
        if p.returncode != 0:
            with lock:
                print(f'BRANCH_FAIL r={r} rc={p.returncode} {p.stderr[-200:]}', flush=True)
            return (r, 'fail', None)
        mm = re.search(r'^BRANCH row=28 r=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)\s*$', p.stdout, re.M)
        if not mm or int(mm.group(1)) != r:
            with lock:
                print(f'BRANCH_BADLOG r={r}: {p.stdout[:200]}', flush=True)
            return (r, 'badlog', None)
        nr, nodes, leaves, valid, found = map(int, mm.groups())
        rec = dict(row=ROW, r=r, rstar=rstar, nodes=nodes, leaves=leaves, valid=valid,
                   found=found, wall_ms=int(round(dt * 1000)))
        tmp = os.path.join(BDIR, f'branch_{r:02d}.json.tmp')
        with open(tmp, 'w') as f:
            json.dump(rec, f, sort_keys=True)
        os.replace(tmp, os.path.join(BDIR, f'branch_{r:02d}.json'))
        with lock:
            print(f'BRANCH_DONE r={r} nodes={nodes} leaves={leaves} valid={valid} found={found} wall={dt:.1f}s', flush=True)
        return (r, 'done', rec)

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(run_one, r) for r in todo]
        for fut in concurrent.futures.as_completed(futs):
            fut.result()
    after = load_existing()
    tot = {k: sum(after[r][k] for r in after) for k in ('nodes', 'leaves', 'valid', 'found')}
    miss = [r for r in range(1, rstar + 1) if r not in after]
    print(f'BRANCH_STATE completed={len(after)}/{rstar} nodes_sum={tot["nodes"]} '
          f'leaves_sum={tot["leaves"]} valid_sum={tot["valid"]} found_sum={tot["found"]} '
          f'residual={len(miss)}', flush=True)
    if not miss:
        # assemble canonical row 28 log (same format as search_q4 single-row output)
        lines = [f'ROW {ROW} nodes={tot["nodes"]} leaves={tot["leaves"]} valid={tot["valid"]} found={tot["found"]}\n',
                 f'DONE q=4 mode=1 rows=1 start={ROW} end={ROW+1} nodes={tot["nodes"]} '
                 f'leaves={tot["leaves"]} valid={tot["valid"]} found={tot["found"]}\n']
        tmp = os.path.join(ROWDIR, 'row_028.log.tmp')
        with open(tmp, 'w') as f:
            f.writelines(lines)
        os.replace(tmp, os.path.join(ROWDIR, 'row_028.log'))
        print(f'ROW_028_ASSEMBLED nodes={tot["nodes"]} leaves={tot["leaves"]} '
              f'valid={tot["valid"]} found={tot["found"]}', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())
