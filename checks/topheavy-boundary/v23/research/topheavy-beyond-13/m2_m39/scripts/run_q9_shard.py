#!/usr/bin/env python3
"""Run one exact q=9,m=39 direct-Kunz shard with the audited fast_search copy.
Reads the prior row shard read-only, writes only to our extension directory.
Usage: run_q9_shard.py SHARD_INDEX [--prior DIR] [--timeout SECONDS]
Exact integer/SHA arithmetic only; wall time is recorded as an integer
outside all search certificates.
"""
import hashlib, os, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
BIN = HERE / 'bin' / 'fast_search'
EXT = HERE / 'data' / 'search_extension' / 'q9'
DONE_RE = re.compile(r'^DONE q=9 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9]+\.[0-9]+s)$')

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b: break
            h.update(b)
    return h.hexdigest()

def read_meta(prior):
    d = prior / 'work' / 'q9'
    lines = (d / 'meta.txt').read_text().splitlines()
    per = {}
    for ln in lines[7:]:
        name, sz, nr, h = ln.split()
        per[name] = (int(sz), int(nr), h)
    return d, per

def main():
    shard = int(sys.argv[1])
    prior = HERE.parent.parent / 'smy1s4cae' / 'm2'
    timeout = None
    args = sys.argv[2:]
    i = 0
    while i < len(args):
        if args[i] == '--prior': prior = Path(args[i+1]); i += 2
        elif args[i] == '--timeout': timeout = int(args[i+1]); i += 2
        else: raise SystemExit(f'unknown arg {args[i]}')
    prior = prior.resolve()
    d, per = read_meta(prior)
    name = f's_{shard:04d}.txt'
    if name not in per:
        raise SystemExit(f'no such shard {name}')
    sz, nr, h = per[name]
    rowp = d / 'shards' / name
    if rowp.stat().st_size != sz or sha256_file(rowp) != h:
        raise SystemExit(f'row shard SHA/size mismatch for {name}')
    EXT.mkdir(parents=True, exist_ok=True)
    out = EXT / f's_{shard:04d}.out'
    if out.exists():
        m = DONE_RE.match(out.read_text().strip())
        if not m or int(m.group(1)) != nr or m.group(3) != '0' or m.group(4) != '0' or m.group(5) != '0':
            raise SystemExit(f'existing {out} malformed or nonzero')
        print(f'ALREADY_DONE shard={shard} {out.read_text().strip()}')
        return
    tmp = EXT / f'.s_{shard:04d}.tmp'
    if tmp.exists(): tmp.unlink()
    env = dict(os.environ, OMP_NUM_THREADS='1')
    t0 = int(time.time())
    with open(tmp, 'wb') as fh:
        try:
            proc = subprocess.run([str(BIN), '9', str(rowp), '1'], stdout=fh,
                                  stderr=subprocess.PIPE, env=env, timeout=timeout)
        except subprocess.TimeoutExpired:
            fh.close(); tmp.unlink(missing_ok=True)
            print(f'TIMEOUT shard={shard} wall={int(time.time())-t0}s (no partial output kept)')
            return 2
    t1 = int(time.time())
    if proc.returncode != 0:
        tmp.unlink(missing_ok=True)
        raise SystemExit(f'fast_search rc={proc.returncode} stderr={proc.stderr[:500]!r}')
    raw = tmp.read_bytes()
    txt = raw.decode().rstrip('\n')
    m = DONE_RE.match(txt)
    if not m:
        tmp.unlink(missing_ok=True)
        raise SystemExit(f'malformed DONE in {name}: {txt!r}')
    if int(m.group(1)) != nr or m.group(3) != '0' or m.group(4) != '0' or m.group(5) != '0':
        tmp.unlink(missing_ok=True)
        raise SystemExit(f'bad values in {name}: {txt!r}')
    out.write_bytes(raw)
    tmp.unlink(missing_ok=True)
    print(f'SHARD_DONE q=9 shard={shard} rows={nr} nodes={m.group(2)} leaves=0 valid=0 found=0 wall={t1-t0}s')

if __name__ == '__main__':
    sys.exit(main())
