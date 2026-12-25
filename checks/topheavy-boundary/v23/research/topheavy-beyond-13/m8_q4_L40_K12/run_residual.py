#!/usr/bin/env python3
"""Resumable exact runner for residual rows 0..39 of D8 (q,|L|)=(4,40).

Each row i is searched by build/search_q4 4 1 i i+1 data/q4_L40_width_feasible.txt.
A completed row log is validated (exact ROW/DONE format, zero leaves/valid/found,
node sums) and atomically saved as search_residual/rows/row_XXX.log.
Nothing is claimed unless all 40 residual rows complete; then
results/search_shards/shard_00_0_40.log is stitched from the exact per-row logs.
"""
import argparse, concurrent.futures, hashlib, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, 'build', 'search_q4')
INP = os.path.join(HERE, 'data', 'q4_L40_width_feasible.txt')
ROWDIR = os.path.join(HERE, 'search_residual', 'rows')
SD = os.path.join(HERE, 'results', 'search_shards')
MAN = os.path.join(HERE, 'results', 'search_shards_manifest.json')

def parse_log_text(txt):
    rows = {}; done = None
    for ln in txt.splitlines():
        if not ln: continue
        if ln.startswith('ROW '):
            t = ln.split()
            i = int(t[1]); kv = {k: int(v) for k, v in (x.split('=') for x in t[2:])}
            if i in rows: raise ValueError('dup row')
            rows[i] = kv
        elif ln.startswith('DONE '):
            if done is not None: raise ValueError('dup done')
            t = ln.split(); done = {k: int(v) for k, v in (x.split('=') for x in t[1:])}
        else:
            raise ValueError('bad line ' + ln[:60])
    if done is None: raise ValueError('no done')
    return rows, done

def validate_row_log(i, txt):
    rows, done = parse_log_text(txt)
    if sorted(rows) != [i]: raise ValueError('row indices')
    kv = rows[i]
    if set(kv) != {'nodes', 'leaves', 'valid', 'found'}: raise ValueError('fields')
    if done.get('q') != 4 or done.get('mode') != 1 or done.get('rows') != 1 \
       or done.get('start') != i or done.get('end') != i + 1:
        raise ValueError('DONE header')
    for k in ('nodes', 'leaves', 'valid', 'found'):
        if done.get(k) != kv[k]: raise ValueError('DONE sum')
    if kv['nodes'] < 0 or kv['leaves'] != 0 or kv['valid'] != 0 or kv['found'] != 0:
        raise ValueError('nonzero leaf/valid/found')
    return kv

def existing_rows():
    out = {}
    if os.path.isdir(ROWDIR):
        for fn in sorted(os.listdir(ROWDIR)):
            m = re.match(r'^row_(\d+)\.log$', fn)
            if not m: continue
            i = int(m.group(1))
            txt = open(os.path.join(ROWDIR, fn)).read()
            out[i] = validate_row_log(i, txt)['nodes']
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--budget-sec', type=int, default=600)
    ap.add_argument('--row-timeout', type=int, default=60)
    ap.add_argument('--rows', type=str, default='')
    args = ap.parse_args()
    os.makedirs(ROWDIR, exist_ok=True)
    deadline = time.time() + args.budget_sec
    done_before = existing_rows()
    default_order = [36, 37, 38, 39, 32, 33, 34, 35, 31, 29, 30,
                     0, 1, 2, 3, 4] + list(range(5, 23)) + [24, 25, 26, 27, 23, 28]
    order = [int(x) for x in args.rows.split(',')] if args.rows else default_order
    todo = [i for i in order if i not in done_before]
    print(f'RESIDUAL_START existing={len(done_before)} todo={len(todo)} workers={args.workers} '
          f'budget={args.budget_sec}s row_timeout={args.row_timeout}s', flush=True)
    lock = __import__('threading').Lock()
    results = []

    def run_one(i):
        rem = deadline - time.time()
        if rem <= 1.0:
            return (i, 'skipped', None)
        tmo = min(args.row_timeout, max(1.0, rem))
        t0 = time.time()
        try:
            p = subprocess.run([BIN, '4', '1', str(i), str(i + 1), INP],
                               capture_output=True, text=True, timeout=tmo)
        except subprocess.TimeoutExpired:
            with lock:
                print(f'ROW_TIMEOUT {i} limit={tmo:.1f}s', flush=True)
            return (i, 'timeout', None)
        dt = time.time() - t0
        if p.returncode != 0:
            with lock:
                print(f'ROW_FAIL {i} rc={p.returncode} {p.stderr[-200:]}', flush=True)
            return (i, 'fail', None)
        try:
            kv = validate_row_log(i, p.stdout)
        except Exception as e:
            with lock:
                print(f'ROW_BADLOG {i}: {e}', flush=True)
            return (i, 'badlog', None)
        tmp = os.path.join(ROWDIR, f'row_{i:03d}.log.tmp')
        with open(tmp, 'w') as f:
            f.write(p.stdout)
        os.replace(tmp, os.path.join(ROWDIR, f'row_{i:03d}.log'))
        with lock:
            print(f'ROW_DONE {i} nodes={kv["nodes"]} wall={dt:.1f}s', flush=True)
        return (i, 'done', kv['nodes'])

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(run_one, i) for i in todo]
        for fut in concurrent.futures.as_completed(futs):
            results.append(fut.result())
    after = existing_rows()
    # read saved shards and combine
    saved_nodes = 0; saved_rows = 0
    for fn in sorted(os.listdir(SD)):
        m = re.match(r'^shard_(\d+)_(\d+)_(\d+)\.log$', fn)
        if not m: continue
        si = int(m.group(1))
        if si == 0: continue
        rows, done = parse_log_text(open(os.path.join(SD, fn)).read())
        saved_rows += len(rows); saved_nodes += done['nodes']
    all_nodes = saved_nodes + sum(after.values())
    h = hashlib.sha256()
    # hash over all completed rows in index order: saved rows 40..3342 plus extension
    saved_map = {}
    for fn in sorted(os.listdir(SD)):
        m = re.match(r'^shard_(\d+)_(\d+)_(\d+)\.log$', fn)
        if not m or int(m.group(1)) == 0: continue
        rows, _ = parse_log_text(open(os.path.join(SD, fn)).read())
        saved_map.update(rows)
    miss = sorted(set(range(40)) - set(after))
    for i in sorted(set(saved_map) | set(after)):
        if i in saved_map:
            v = saved_map[i]
            h.update(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n'.encode())
        else:
            # extension row: reconstruct fields from saved log text
            txt = open(os.path.join(ROWDIR, f'row_{i:03d}.log')).read()
            rows, _ = parse_log_text(txt); v = rows[i]
            h.update(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n'.encode())
    print(f'RESIDUAL_STATE completed_rows={saved_rows + len(after)}/3343 '
          f'completed_shards={83 + (1 if not miss else 0)}/84 nodes={all_nodes} '
          f'leaves=0 valid=0 found=0 partial_row_sha256={h.hexdigest()} '
          f'residual={len(miss)}', flush=True)
    if not miss:
        # stitch shard 00 in canonical search_q4 output format
        lines = []
        n0 = 0
        for i in range(0, 40):
            rows, _ = parse_log_text(open(os.path.join(ROWDIR, f'row_{i:03d}.log')).read())
            v = rows[i]
            lines.append(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} valid={v["valid"]} found={v["found"]}\n')
            n0 += v['nodes']
        lines.append(f'DONE q=4 mode=1 rows=40 start=0 end=40 nodes={n0} leaves=0 valid=0 found=0\n')
        tmp = os.path.join(SD, 'shard_00_0_40.log.tmp')
        with open(tmp, 'w') as f:
            f.writelines(lines)
        os.replace(tmp, os.path.join(SD, 'shard_00_0_40.log'))
        print(f'SHARD_00_STITCHED rows=40 nodes={n0}', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())
