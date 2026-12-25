#!/usr/bin/env python3
"""Bounded two-worker exact q=9 shard extension in our own directory.
Processes deterministic shards in increasing index order, never touching the
prior package. Each completed shard log is validated by run_q9_shard.py.
Usage: run_q9_batch.py --budget SECONDS [--workers 2] [--per-shard-timeout S] [--max-shards N]
Wall/integer timing only; all search data are exact logs.
"""
import argparse, concurrent.futures, subprocess, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent.parent
EXT = HERE / 'data' / 'search_extension' / 'q9'
PRIOR = HERE.parent.parent / 'smy1s4cae' / 'm2'

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--budget', type=int, default=900)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--per-shard-timeout', type=int, default=900)
    ap.add_argument('--max-shards', type=int, default=1000)
    args = ap.parse_args()
    if args.workers < 1 or args.workers > 2:
        raise SystemExit('workers must be 1 or 2')
    EXT.mkdir(parents=True, exist_ok=True)
    # pending shards: 0..154 not present in prior or our extension
    prior_logs = PRIOR / 'work' / 'q9' / 'logs'
    pending = []
    for i in range(155):
        if not (prior_logs / f's_{i:04d}.out').exists() and not (EXT / f's_{i:04d}.out').exists():
            pending.append(i)
    print(f'EXTENSION_PENDING {len(pending)} shards: {pending[:20]}{"..." if len(pending)>20 else ""}', flush=True)
    t0 = time.monotonic()
    started = completed = 0
    idx = 0
    running = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        while (idx < len(pending) and started < args.max_shards) or running:
            while len(running) < args.workers and idx < len(pending) and started < args.max_shards:
                if (time.monotonic() - t0) >= args.budget:
                    break
                shard = pending[idx]; idx += 1; started += 1
                cmd = [sys.executable, str(HERE / 'scripts' / 'run_q9_shard.py'), str(shard),
                       '--prior', str(PRIOR), '--timeout', str(args.per_shard_timeout)]
                fut = ex.submit(subprocess.run, cmd, capture_output=True, text=True)
                running[fut] = (shard, time.monotonic())
                print(f'LAUNCH shard={shard}', flush=True)
            if not running:
                break
            done, _ = concurrent.futures.wait(list(running.keys()), return_when=concurrent.futures.FIRST_COMPLETED)
            for fut in done:
                shard, ts = running.pop(fut)
                res = fut.result()
                wall = int(time.monotonic() - ts)
                out = res.stdout.strip()
                err = res.stderr.strip()
                print(f'FINISH shard={shard} rc={res.returncode} wall={wall}s out={out} err={err[:200]}', flush=True)
                if res.returncode == 0 and out.startswith('SHARD_DONE'):
                    completed += 1
                if res.returncode == 2 and out.startswith('TIMEOUT'):
                    print(f'SHARD_ABANDONED shard={shard} (timeout; no partial output)', flush=True)
    # summary of contiguous prefix
    combined = []
    for i in range(155):
        if (prior_logs / f's_{i:04d}.out').exists() or (EXT / f's_{i:04d}.out').exists():
            combined.append(i)
    K = 0
    while K in combined: K += 1
    print(f'EXTENSION_BATCH_DONE started={started} completed={completed} total_wall={int(time.monotonic()-t0)}s contiguous_prefix={K}')

if __name__ == '__main__':
    main()
