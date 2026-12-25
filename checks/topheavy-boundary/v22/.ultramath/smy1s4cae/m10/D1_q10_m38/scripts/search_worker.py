#!/usr/bin/env python3
import os, re, subprocess, sys, time
from pathlib import Path
D = Path(__file__).resolve().parent.parent
BIN = D / 'bin/fast_search'
SH = D / 'work/m38/shards_rows_q10_m38'
LOGS = D / 'work/m38/logs_rows_q10_m38'
CHUNK = 500000; NSH = 390; LAST = 86675
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
def expected_rows(i): return CHUNK if i < NSH - 1 else LAST
def main():
    w = int(sys.argv[1]); budget = int(sys.argv[2]); t0 = int(sys.argv[3])
    idxs = [int(x) for x in sys.argv[4].split(',') if x]
    print(f'WORKER {w} start idxs={len(idxs)} range={idxs[0]}..{idxs[-1]}', flush=True)
    env = dict(os.environ); env['OMP_NUM_THREADS'] = '1'
    done = 0
    for i in idxs:
        log = LOGS / f's_{i:04d}.out'
        if log.exists():
            continue
        elapsed = time.time() - t0
        if elapsed >= budget:
            print(f'WORKER {w} BUDGET reached elapsed={elapsed:.1f}s before s_{i:04d}', flush=True)
            break
        shard = SH / f's_{i:04d}.txt'
        tmp = LOGS / f'.s_{i:04d}.{os.getpid()}.tmp'
        ts = time.time()
        with open(tmp, 'wb') as out:
            rc = subprocess.call([str(BIN), '10', str(shard), '1'], stdout=out, env=env)
        dt = time.time() - ts
        if rc != 0:
            print(f'WORKER {w} FAIL rc={rc} s_{i:04d}', flush=True); sys.exit(3)
        raw = tmp.read_bytes()
        lines = raw.decode().rstrip('\n').split('\n')
        if len(lines) != 1: print(f'WORKER {w} BAD lines s_{i:04d}', flush=True); sys.exit(3)
        m = DONE_RE.match(lines[0])
        if not m:
            print(f'WORKER {w} BAD DONE s_{i:04d}: {lines[0]!r}', flush=True); sys.exit(3)
        q, rows, nodes, leaves, valid, found = map(int, m.groups()[:6])
        if q != 10 or rows != expected_rows(i) or leaves or valid or found:
            print(f'WORKER {w} BAD content s_{i:04d}: {lines[0]!r}', flush=True); sys.exit(3)
        os.replace(tmp, log)
        done += 1
        print(f'WORKER {w} shard s_{i:04d} done nodes={nodes} wall={dt:.1f}s elapsed={time.time()-t0:.1f}s', flush=True)
    print(f'WORKER {w} END done={done} elapsed={time.time()-t0:.1f}s', flush=True)
if __name__ == '__main__':
    main()
