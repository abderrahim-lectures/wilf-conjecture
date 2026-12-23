#!/usr/bin/env python3
"""Filter a signature file to rows whose (alpha,p,alpha_q) key is in a survivor-key JSONL file."""
import json, sys

if __name__ == '__main__':
    q = int(sys.argv[1])
    sigfile, keyfile, outfile = sys.argv[2], sys.argv[3], sys.argv[4]
    keys = set()
    for ln in open(keyfile):
        r = json.loads(ln)
        keys.add((tuple(r['alpha']), tuple(r['p']), r['aq']))
    cnt = 0
    total = 0
    with open(outfile, 'w') as fout:
        for ln in open(sigfile):
            t = list(map(int, ln.split()))
            if len(t) < 2 * q + 6:
                continue
            total += 1
            a = tuple(t[1:q])
            ps = tuple(t[q:2 * q - 2])
            aq = t[2 * q - 2 + 3]
            p = (a[0] + 1,) + ps
            if (a, p, aq) in keys:
                fout.write(ln)
                cnt += 1
    print(f"q={q} rows_total={total} rows_kept={cnt} keys={len(keys)}")
