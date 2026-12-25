#!/usr/bin/env python3
"""Bounded exact resumable search extension for D1 (q,m)=(10,38).

Reads existing canonical logs from the saved read-only package and from this
directory's ext_logs/, then runs the accepted exact binary fast_search (mode 1,
OMP_NUM_THREADS=1) on missing deterministic shards s_XXXX.txt from
.../m10/D1_q10_m38/work/m38/shards_rows_q10_m38 in ascending canonical index
order.  New logs are written atomically into ext_logs/ only.  Wall budget and
per-shard timeout are integer seconds; all log assertions are exact integers.
"""
import argparse, hashlib, os, re, subprocess, sys, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PKG = REPO / '.ultramath/smy1s4cae/m10/D1_q10_m38'
SH = PKG / 'work/m38/shards_rows_q10_m38'
LOGS = PKG / 'work/m38/logs_rows_q10_m38'
BIN = PKG / 'bin/fast_search'
EXT = HERE / 'ext_logs'
Q = 10; NSH = 390; CHUNK = 500000; LAST = 86675; ROWS = 194586675
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=[0-9.]+s$')

def expected_rows(i):
    return LAST if i == NSH - 1 else CHUNK

def parse_log(path, i):
    raw = path.read_bytes()
    if not raw.endswith(b'\n'):
        raise AssertionError(f'{path}: no newline')
    txt = raw.decode('ascii')
    if txt.count('\n') != 1:
        raise AssertionError(f'{path}: lines')
    m = DONE_RE.match(txt[:-1])
    if not m:
        raise AssertionError(f'{path}: bad DONE {txt!r}')
    q, rows, nodes, leaves, valid, found = map(int, m.groups())
    if q != Q or rows != expected_rows(i) or leaves or valid or found or nodes < 0:
        raise AssertionError(f'{path}: content mismatch')
    return raw, rows, nodes

def scan_logs():
    present = {}
    for p in sorted(LOGS.glob('s_*.out')):
        i = int(p.name[2:6])
        raw, rows, nodes = parse_log(p, i)
        present[i] = (p, raw, rows, nodes)
    if EXT.exists():
        for p in sorted(EXT.glob('s_*.out')):
            m = re.match(r'^s_(\d{4})\.out$', p.name)
            if not m:
                raise AssertionError(f'bad ext log {p.name}')
            i = int(m.group(1))
            if i >= NSH or i in present:
                raise AssertionError(f'duplicate/range ext log {i}')
            raw, rows, nodes = parse_log(p, i)
            present[i] = (p, raw, rows, nodes)
    return present

def aggregate(present):
    K = 0
    while K in present:
        K += 1
    canon = hashlib.sha256(); man = []; rows = nodes = 0
    for i in range(K):
        p, raw, r, n = present[i]
        canon.update(raw); man.append(f'{hashlib.sha256(raw).hexdigest()}  s_{i:04d}.out\n'.encode())
        rows += r; nodes += n
    mb = b''.join(man)
    crows = cnodes = 0
    for i in sorted(present):
        crows += present[i][2]; cnodes += present[i][3]
    return {'prefix': K, 'rows': rows, 'nodes': nodes, 'canon': canon.hexdigest(),
            'manifest': hashlib.sha256(mb).hexdigest(),
            'completed_set': len(present), 'completed_rows': crows, 'completed_nodes': cnodes,
            'extra': [i for i in sorted(present) if i >= K],
            'residual_shards': NSH - K, 'residual_rows': ROWS - rows,
            'missing': [i for i in range(K, NSH) if i not in present]}

def run_worker(wid, idxs, budget, per_shard_timeout, print_lock):
    EXT.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ); env['OMP_NUM_THREADS'] = '1'
    t0 = int(time.time())
    deadline = t0 + budget
    done = 0
    for i in idxs:
        if (EXT / f's_{i:04d}.out').exists() or (LOGS / f's_{i:04d}.out').exists():
            continue
        now = int(time.time())
        rem = deadline - now
        if rem <= 0:
            with print_lock:
                print(f'WORKER {wid} BUDGET reached before s_{i:04d} elapsed={now-t0}s', flush=True)
            break
        limit = rem if per_shard_timeout <= 0 else min(rem, per_shard_timeout)
        shard = SH / f's_{i:04d}.txt'
        tmp = EXT / f'.s_{i:04d}.tmp.{os.getpid()}.{wid}'
        if tmp.exists():
            tmp.unlink()
        ts = int(time.time())
        try:
            with open(tmp, 'wb') as out:
                cp = subprocess.run([str(BIN), str(Q), str(shard), '1'], stdout=out,
                                    stderr=subprocess.PIPE, timeout=limit, env=env)
            rc = cp.returncode
        except subprocess.TimeoutExpired:
            if tmp.exists():
                tmp.unlink()
            with print_lock:
                print(f'WORKER {wid} TIMEOUT s_{i:04d} limit={limit}s elapsed={int(time.time())-t0}s', flush=True)
            break
        dt = int(time.time()) - ts
        if rc != 0:
            if tmp.exists():
                tmp.unlink()
            with print_lock:
                print(f'WORKER {wid} FAIL rc={rc} s_{i:04d} stderr={cp.stderr[:200]!r}', flush=True)
            break
        try:
            raw, r, n = parse_log(tmp, i)
        except AssertionError as e:
            tmp.unlink()
            with print_lock:
                print(f'WORKER {wid} BAD_LOG s_{i:04d}: {e}', flush=True)
            break
        os.replace(tmp, EXT / f's_{i:04d}.out')
        done += 1
        with print_lock:
            print(f'WORKER {wid} shard s_{i:04d} done rows={r} nodes={n} wall={dt}s elapsed={int(time.time())-t0}s', flush=True)
    with print_lock:
        print(f'WORKER {wid} END done={done} elapsed={int(time.time())-t0}s', flush=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--budget', type=int, default=1080, help='wall budget in integer seconds (default 1080 = 18 min)')
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--per-shard-timeout', type=int, default=0, help='0 means limited only by remaining budget')
    ap.add_argument('--max-new', type=int, default=0, help='max shards to start (0 = unlimited)')
    ap.add_argument('--queue-offset', type=int, default=0, help='skip this many missing indices before queueing (for testing)')
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()
    if args.workers < 1 or args.workers > 2:
        raise SystemExit('workers must be 1 or 2')
    EXT.mkdir(parents=True, exist_ok=True)
    for p in EXT.glob('.s_*.tmp.*'):
        p.unlink()
    present = scan_logs()
    before = aggregate(present)
    print(f'RESUME_START completed={before["completed_set"]} prefix={before["prefix"]} rows_prefix={before["rows"]} nodes_prefix={before["nodes"]} residual_rows={before["residual_rows"]}', flush=True)
    missing = before['missing'][args.queue_offset:]
    if args.max_new > 0:
        missing = missing[:args.max_new]
    if args.dry_run:
        print(f'DRY_RUN next_missing={missing[:20]} count={len(missing)}', flush=True)
        return
    slices = [missing[w::args.workers] for w in range(args.workers)]
    print_lock = threading.Lock()
    threads = []
    t0 = int(time.time())
    for w in range(args.workers):
        if not slices[w]:
            continue
        th = threading.Thread(target=run_worker, args=(w, slices[w], args.budget,
                                                       args.per_shard_timeout, print_lock))
        th.start(); threads.append(th)
    for th in threads:
        th.join()
    dt = int(time.time()) - t0
    present = scan_logs()
    after = aggregate(present)
    print(f'RESUME_DONE elapsed={dt}s completed={after["completed_set"]} prefix={after["prefix"]}/{NSH} rows_prefix={after["rows"]} nodes_prefix={after["nodes"]} canon={after["canon"]} manifest={after["manifest"]} completed_rows={after["completed_rows"]} completed_nodes={after["completed_nodes"]} extras={len(after["extra"])} residual_shards={after["residual_shards"]} residual_rows={after["residual_rows"]}', flush=True)
    if after['prefix'] < NSH:
        print('NOT_AN_EXCLUSION: partial exact wall only', flush=True)
    (HERE / 'resume_last_summary.txt').write_text(
        f'elapsed={dt}\ncompleted_shards={after["completed_set"]}\ncompleted_rows={after["completed_rows"]}\ncompleted_nodes={after["completed_nodes"]}\n'
        f'prefix_shards={after["prefix"]}\nprefix_rows={after["rows"]}\nprefix_nodes={after["nodes"]}\n'
        f'canonical_log_sha={after["canon"]}\nlog_manifest_sha={after["manifest"]}\n'
        f'extra_nonprefix_indices={after["extra"]}\nresidual_shards={after["residual_shards"]}\nresidual_rows={after["residual_rows"]}\n')

if __name__ == '__main__':
    main()
