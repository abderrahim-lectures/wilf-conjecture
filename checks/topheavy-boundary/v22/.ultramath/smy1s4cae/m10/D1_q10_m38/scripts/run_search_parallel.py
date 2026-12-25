#!/usr/bin/env python3
"""Exact resumable sharded search driver for (q,m)=(10,38).
Uses audited D9 fast_search (mode 1, OMP_NUM_THREADS=1, exact integers, no node cap).
Completed logs s_XXXX.out are validated and skipped; atomic .tmp + rename.
Workers take disjoint contiguous slices of the missing-index list; each worker
processes its slice in ascending order.  Budget (seconds) stops cleanly before
starting a new shard once elapsed >= budget.  Exact integer/SHA assertions only.
"""
import hashlib, os, re, subprocess, sys, time
from pathlib import Path
D = Path(__file__).resolve().parent.parent
BIN = D / 'bin/fast_search'
SH = D / 'work/m38/shards_rows_q10_m38'
LOGS = D / 'work/m38/logs_rows_q10_m38'
Q = 10; NSH = 390; CHUNK = 500000; ROWS = 194586675; LAST = 86675
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')

def expected_rows(i):
    return CHUNK if i < NSH - 1 else LAST

def parse_log(path, i):
    raw = path.read_bytes()
    lines = raw.decode().rstrip('\n').split('\n')
    if len(lines) != 1:
        raise AssertionError(f'{path}: {len(lines)} lines')
    m = DONE_RE.match(lines[0])
    if not m:
        raise AssertionError(f'{path}: bad DONE {lines[0]!r}')
    q, rows, nodes, leaves, valid, found = map(int, m.groups()[:6])
    if q != Q or rows != expected_rows(i):
        raise AssertionError(f'{path}: q/rows mismatch')
    if leaves or valid or found:
        raise AssertionError(f'{path}: nonzero leaves/valid/found')
    return nodes

def main():
    args = sys.argv[1:]
    limit = int(args[0]) if len(args) > 0 else NSH
    nworkers = int(args[1]) if len(args) > 1 else 2
    budget = int(args[2]) if len(args) > 2 else 2700
    LOGS.mkdir(parents=True, exist_ok=True)
    # validate any existing logs
    existing = {}
    for p in sorted(LOGS.glob('s_*.out')):
        stem = p.stem
        if not re.match(r'^s_\d{4}$', stem):
            raise AssertionError(f'unexpected log name {p.name}')
        i = int(stem[2:])
        if i >= NSH:
            raise AssertionError(f'log index out of range {i}')
        existing[i] = parse_log(p, i)
    missing = [i for i in range(limit) if i not in existing]
    # cleanup stale tmp files from killed runs
    for p in LOGS.glob('.s_*.tmp'):
        p.unlink()
    print(f'DRIVER_START limit={limit} workers={nworkers} budget={budget} completed={len(existing)} missing={len(missing)}', flush=True)
    # split missing contiguously among nworkers
    if nworkers == 1:
        slices = [missing]
    else:
        # interleaved split: both workers advance the low frontier together,
        # keeping completed logs nearly contiguous (at most one gap per boundary).
        slices = [missing[w::nworkers] for w in range(nworkers)]
    t0 = time.time()
    procs = []
    logfiles = []
    for w in range(nworkers):
        if not slices[w]:
            continue
        lf = D / 'logs' / f'search_worker_{w}_{int(t0)}.log'
        logfiles.append(lf)
        f = open(lf, 'w')
        env = dict(os.environ); env['OMP_NUM_THREADS'] = '1'
        cmd = [sys.executable, str(D / 'scripts/search_worker.py'), str(w), str(budget),
               str(int(t0)), ','.join(map(str, slices[w]))]
        p = subprocess.Popen(cmd, stdout=f, stderr=subprocess.STDOUT, env=env)
        procs.append((w, p, f, lf))
    for w, p, f, lf in procs:
        p.wait(); f.close()
    dt = time.time() - t0
    # final validation/aggregate
    print(f'DRIVER_DONE elapsed={dt:.1f}s', flush=True)
    subprocess.call([sys.executable, str(D / 'scripts/aggregate_partial.py')])

if __name__ == '__main__':
    main()
