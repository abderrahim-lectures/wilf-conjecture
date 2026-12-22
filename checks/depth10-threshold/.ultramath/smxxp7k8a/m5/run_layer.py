#!/usr/bin/env python3
"""Run exact certification of a single (q,L) layer:
 1. enumerate all partitions lambda of Delta=L-q with parts<=q-1;
 2. compute exact h, Ppos, Pany, B3 margin; for negative-margin m compute
    exact B_match; B_match<T kills immediately;
 3. for each remaining (lambda,m) and rho in 0..m-2 run exact full-Kunz
    CNF + D>=T via cadical; empty domains are certified by reason.
Writes one JSONL record per task into results/<q>_<L>.jsonl.
All arithmetic Python ints."""
import sys, os, json, time, argparse
from multiprocessing import Pool
from collections import Counter
from lib_exact import partitions, pair_data, b_match, adm
from solver_core import check_task

HERE = os.path.dirname(os.path.abspath(__file__))

def build_layer_tasks(q, L):
    Delta = L - q
    parts = list(partitions(Delta, q - 1))
    negpairs = []
    matched = []
    tasks = []
    for lam in parts:
        h, Ppos, Pany, _ = pair_data(lam, q)
        if Pany == 0:
            continue
        m0 = max(20, h + 2)
        mmax = (Pany * L - 1) // Delta
        for m in range(m0, mmax + 1):
            B = min(Pany, Ppos + m - 1 - h)
            if m * Delta >= B * L:
                continue
            T = (m * Delta) // L + 1
            Bm, _, _, _ = b_match(lam, q, m)
            if Bm is None:
                continue
            rec = (q, L, lam, m, T, Bm, B, Ppos, Pany, h)
            negpairs.append(rec)
            if Bm < T:
                matched.append(rec)
                continue
            for rho in range(0, m - 1):
                tasks.append((q, L, lam, m, T, rho))
    return parts, negpairs, matched, tasks

def work(task):
    q, L, lam, m, T, rho = task
    t0 = time.time()
    to = float(os.environ.get('SOLVER_TIMEOUT','120'))
    rec = check_task(lam, q, m, rho, T, timeout=to, include_kunz=True)
    out = {
        'q': q, 'L': L, 'lam': list(lam), 'm': m, 'T': T, 'rho': rho,
        'status': rec['status'], 'kind': rec.get('kind'),
        'nvars': rec.get('nvars'), 'nclauses': rec.get('nclauses'),
        'secs': round(time.time() - t0, 3),
    }
    if rec['status'] == 'empty':
        out['reason'] = rec.get('reason')
    if rec['status'] == 'sat':
        out['sat'] = True
        out['check'] = rec.get('check')
        if rec.get('check', {}).get('ok'):
            out['COUNTEREXAMPLE'] = True
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('q', type=int); ap.add_argument('L', type=int)
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--timeout', type=float, default=None)
    args = ap.parse_args()
    q, L = args.q, args.L
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    parts, negpairs, matched, tasks = build_layer_tasks(q, L)
    outpath = os.path.join(HERE, 'results', '%d_%d.jsonl' % (q, L))
    meta = {
        'q': q, 'L': L, 'Delta': L - q, 'n_partitions': len(parts),
        'n_negpairs': len(negpairs), 'n_matched_by_Bmatch': len(matched),
        'n_tasks': len(tasks),
        'matched': [{'lam': list(r[2]), 'm': r[3], 'T': r[4], 'Bm': r[5]} for r in matched],
    }
    with open(os.path.join(HERE, 'results', '%d_%d_meta.json' % (q, L)), 'w') as fh:
        json.dump(meta, fh, indent=1)
    print("layer q=%d L=%d partitions=%d negpairs=%d Bmatch_kills=%d tasks=%d" %
          (q, L, len(parts), len(negpairs), len(matched), len(tasks)), flush=True)
    # resume support
    done = set()
    if os.path.exists(outpath):
        for line in open(outpath):
            line = line.strip()
            if line:
                r = json.loads(line)
                done.add((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']))
    todo = [t for t in tasks if (t[0], t[1], tuple(t[2]), t[3], t[4], t[5]) not in done]
    print("already_done=%d todo=%d" % (len(done), len(todo)), flush=True)
    t0 = time.time()
    stats = Counter()
    bad = []
    with open(outpath, 'a') as out, Pool(args.procs) as pool:
        for i, rec in enumerate(pool.imap_unordered(work, todo, chunksize=1), 1):
            out.write(json.dumps(rec) + "\n")
            stats[rec['status']] += 1
            if rec['status'] not in ('unsat', 'empty'):
                bad.append(rec)
                print("NONKILL", json.dumps(rec)[:500], flush=True)
            if i % 20 == 0 or i == len(todo):
                out.flush()
                print("progress %d/%d stats=%s %.1fs" % (i, len(todo), dict(stats), time.time()-t0), flush=True)
    # final classify from complete file
    cnt = Counter()
    for line in open(outpath):
        r = json.loads(line)
        cnt[(r['status'], r.get('reason', ''))] += 1
    print("FINAL q=%d L=%d records=%d statuses=%s" % (q, L, sum(cnt.values()), dict(cnt)), flush=True)
    print("OK" if all(s in ('unsat','empty') for s,_ in cnt) and sum(cnt.values()) == len(tasks) else "FAIL", flush=True)

if __name__ == '__main__':
    main()
