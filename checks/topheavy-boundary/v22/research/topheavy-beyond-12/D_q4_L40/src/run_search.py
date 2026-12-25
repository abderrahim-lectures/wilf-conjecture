#!/usr/bin/env python3
"""Deterministic sharded, resumable exact-search driver.

Splits rows 0..N-1 into fixed-size shards, runs the exact search binary on
each shard, validates every shard's ROW/DONE log, and writes a canonical
merged log with one ROW line per input row in global index order.
All counts are exact Python integers.
"""
import argparse, hashlib, json, os, shutil, subprocess, sys


def parse_log(path, start, end):
    rows = {}
    done = None
    with open(path) as f:
        for ln in f:
            ln = ln.rstrip('\n')
            if ln.startswith('ROW '):
                t = ln.split()
                i = int(t[1])
                kv = dict(x.split('=') for x in t[2:])
                if i in rows:
                    raise ValueError(f'duplicate ROW {i} in {path}')
                rows[i] = {k: int(v) for k, v in kv.items()}
            elif ln.startswith('DONE '):
                if done is not None:
                    raise ValueError(f'multiple DONE in {path}')
                t = ln.split()
                kv = dict(x.split('=') for x in t[1:])
                done = {k: int(v) for k, v in kv.items()}
            else:
                raise ValueError(f'unexpected line in {path}: {ln[:80]}')
    if done is None:
        raise ValueError(f'missing DONE in {path}')
    expected_idx = list(range(start, end))
    if sorted(rows.keys()) != expected_idx:
        raise ValueError(f'row indices mismatch in {path}')
    if done['start'] != start or done['end'] != end or done['rows'] != end - start:
        raise ValueError(f'DONE range mismatch in {path}')
    for k in ('nodes', 'leaves', 'valid', 'found'):
        if sum(rows[i][k] for i in rows) != done[k]:
            raise ValueError(f'DONE {k} mismatch in {path}')
    return rows, done


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('binary')
    ap.add_argument('q', type=int)
    ap.add_argument('mode', type=int)
    ap.add_argument('input')
    ap.add_argument('outdir')
    ap.add_argument('canonical_out')
    ap.add_argument('--shard-size', type=int, default=40)
    ap.add_argument('--resume', action='store_true')
    ap.add_argument('--summary-json')
    args = ap.parse_args()

    with open(args.input) as f:
        n = sum(1 for ln in f if ln.strip())
    if args.shard_size <= 0:
        raise SystemExit('bad shard size')
    if args.resume:
        os.makedirs(args.outdir, exist_ok=True)
    else:
        if os.path.isdir(args.outdir):
            shutil.rmtree(args.outdir)
        os.makedirs(args.outdir, exist_ok=True)

    shards = []
    global_rows = {}
    for si, start in enumerate(range(0, n, args.shard_size)):
        end = min(n, start + args.shard_size)
        logpath = os.path.join(args.outdir, f'shard_{si:02d}_{start}_{end}.log')
        need_run = True
        if args.resume and os.path.exists(logpath):
            try:
                parse_log(logpath, start, end)
                need_run = False
            except Exception:
                need_run = True
        if need_run:
            cmd = [args.binary, str(args.q), str(args.mode), str(start), str(end), args.input]
            p = subprocess.run(cmd, capture_output=True, text=True)
            if p.returncode != 0:
                print('SEARCH FAILED', cmd, p.stdout[-1000:], p.stderr[-1000:])
                return 1
            with open(logpath, 'w') as f:
                f.write(p.stdout)
        rows, done = parse_log(logpath, start, end)
        shards.append(dict(index=si, start=start, end=end, file=os.path.basename(logpath),
                           sha256=hashlib.sha256(open(logpath, 'rb').read()).hexdigest(),
                           nodes=done['nodes'], leaves=done['leaves'],
                           valid=done['valid'], found=done['found']))
        for i, v in rows.items():
            if i in global_rows:
                raise ValueError(f'duplicate global row {i}')
            global_rows[i] = (logpath, v)

    if sorted(global_rows.keys()) != list(range(n)):
        raise ValueError('global row coverage mismatch')

    totals = {k: sum(v[k] for _, v in global_rows.values())
              for k in ('nodes', 'leaves', 'valid', 'found')}
    tmp = args.canonical_out + '.tmp'
    with open(tmp, 'w') as out:
        for i in range(n):
            _, v = global_rows[i]
            out.write(f'ROW {i} nodes={v["nodes"]} leaves={v["leaves"]} '
                      f'valid={v["valid"]} found={v["found"]}\n')
        out.write(f'DONE q={args.q} mode={args.mode} rows={n} '
                  f'nodes={totals["nodes"]} leaves={totals["leaves"]} '
                  f'valid={totals["valid"]} found={totals["found"]}\n')
    os.replace(tmp, args.canonical_out)
    csha = hashlib.sha256(open(args.canonical_out, 'rb').read()).hexdigest()
    summary = dict(q=args.q, mode=args.mode, rows=n, shard_size=args.shard_size,
                   shards=shards, totals=totals, canonical=os.path.basename(args.canonical_out),
                   canonical_sha256=csha)
    if args.summary_json:
        with open(args.summary_json, 'w') as f:
            json.dump(summary, f, indent=2, sort_keys=True)
    print(f'SHARDED_SEARCH_DONE q={args.q} mode={args.mode} rows={n} '
          f'nodes={totals["nodes"]} leaves={totals["leaves"]} '
          f'valid={totals["valid"]} found={totals["found"]} sha256={csha}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
