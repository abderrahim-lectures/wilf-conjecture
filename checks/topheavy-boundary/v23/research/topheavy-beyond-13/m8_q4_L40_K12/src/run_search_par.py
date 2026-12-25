#!/usr/bin/env python3
"""Parallel deterministic resumable sharded exact-search driver (same shard
layout and log format as run_search.py; completed shards are independent logs)."""
import argparse, concurrent.futures, hashlib, json, os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_search

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('binary'); ap.add_argument('q', type=int); ap.add_argument('mode', type=int)
    ap.add_argument('input'); ap.add_argument('outdir'); ap.add_argument('--shard-size', type=int, default=40)
    ap.add_argument('--workers', type=int, default=8)
    args = ap.parse_args()
    with open(args.input) as f:
        n = sum(1 for ln in f if ln.strip())
    os.makedirs(args.outdir, exist_ok=True)
    specs = []
    for si, start in enumerate(range(0, n, args.shard_size)):
        end = min(n, start + args.shard_size)
        logpath = os.path.join(args.outdir, f'shard_{si:02d}_{start}_{end}.log')
        specs.append((si, start, end, logpath))
    def run_one(spec):
        si, start, end, logpath = spec
        if os.path.exists(logpath):
            try:
                run_search.parse_log(logpath, start, end)
                return (si, 'skip', 0)
            except Exception:
                pass
        t0 = time.time()
        p = subprocess.run([args.binary, str(args.q), str(args.mode), str(start), str(end), args.input],
                           capture_output=True, text=True)
        if p.returncode != 0:
            return (si, 'fail', p.returncode)
        tmp = logpath + '.tmp'
        with open(tmp, 'w') as f:
            f.write(p.stdout)
        try:
            run_search.parse_log(tmp, start, end)
        except Exception as e:
            os.remove(tmp)
            print('BAD_LOG shard', si, e, flush=True)
            return (si, 'bad', 0)
        os.replace(tmp, logpath)
        dt = time.time() - t0
        print(f'SHARD_DONE {si} rows={end-start} wall={dt:.1f}s', flush=True)
        return (si, 'done', dt)
    pending = [(si, 'pending', 0) for si in range(len(specs))]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(run_one, spec) for spec in specs]
        done = skip = fail = 0
        for fut in concurrent.futures.as_completed(futs):
            si, st, info = fut.result()
            if st == 'done': done += 1
            elif st == 'skip': skip += 1
            else: fail += 1
    print(f'SEARCH_PAR_SUMMARY shards={len(specs)} done={done} skip={skip} fail={fail} rows={n}')
    return 0 if fail == 0 else 1

if __name__ == '__main__':
    sys.exit(main())
