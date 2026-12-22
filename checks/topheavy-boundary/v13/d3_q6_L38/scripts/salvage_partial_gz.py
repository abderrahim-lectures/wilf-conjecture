#!/usr/bin/env python3
"""Recover complete JSON lines from a gzip file truncated by process kill.
Writes a clean gzip with the recovered lines.  Reports count and unique keys."""
import gzip, json, sys, hashlib

def key_of(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'])

def main():
    src, dst = sys.argv[1], sys.argv[2]
    lines = []
    try:
        with gzip.open(src, 'rt') as f:
            for line in f:
                s = line.strip()
                if s:
                    json.loads(s)  # validates complete JSON
                    lines.append(s)
    except EOFError:
        pass
    keys = set()
    out = []
    for s in lines:
        rec = json.loads(s)
        k = key_of(rec)
        if k in keys:
            continue
        keys.add(k)
        out.append(s)
    with gzip.open(dst, 'wt') as g:
        for s in out:
            g.write(s + '\n')
    h = hashlib.sha256(open(dst, 'rb').read()).hexdigest()
    print(f'{dst}: lines={len(out)} unique_keys={len(keys)} sha256={h}')
    return 0

if __name__ == '__main__':
    sys.exit(main())
