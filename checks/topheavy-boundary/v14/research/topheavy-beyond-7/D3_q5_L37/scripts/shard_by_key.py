#!/usr/bin/env python3
"""Split a signature-row file into n shards by (alpha,p,alpha_q) key.
Rows of the same key land in the same shard; key order (first appearance) is preserved.
Usage: shard_by_key.py q n sigfile outprefix
"""
import sys

def main():
    q = int(sys.argv[1]); nsh = int(sys.argv[2]); sigfile = sys.argv[3]; pref = sys.argv[4]
    outs = [open(f'{pref}{s}.txt', 'w') for s in range(nsh)]
    seen = {}
    nrows = 0
    for ln in open(sigfile):
        t = ln.split()
        if len(t) < 2 * q + 6:
            continue
        key = (tuple(t[1:q]), tuple(t[q:2*q-2]), t[2*q+1])
        s = seen.get(key)
        if s is None:
            s = len(seen) % nsh
            seen[key] = s
        outs[s].write(ln)
        nrows += 1
    for o in outs:
        o.close()
    print(f'keys={len(seen)} rows={nrows} shards={nsh}')

if __name__ == '__main__':
    main()
