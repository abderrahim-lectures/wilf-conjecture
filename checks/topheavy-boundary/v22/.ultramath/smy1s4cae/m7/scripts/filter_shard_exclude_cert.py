#!/usr/bin/env python3
"""Write a shard file with rows whose (alpha,p,aq) key is not in a recovered
certificate jsonl.gz removed.  Preserves original row order and bytes."""
import gzip, json, sys
q = int(sys.argv[1])
shard, certfile, out = sys.argv[2], sys.argv[3], sys.argv[4]
keys = set()
with gzip.open(certfile, 'rt') as f:
    for ln in f:
        rec = json.loads(ln)
        keys.add((tuple(rec['alpha']), tuple(rec['p']), rec['aq']))
n_in = n_out = n_keysk = 0
with open(shard) as fi, open(out, 'w') as fo:
    for ln in fi:
        t = ln.split()
        if len(t) < 2 * q + 6:
            continue
        ti = list(map(int, t))
        a = tuple(ti[1:q])
        ps = tuple(ti[q:2*q-2])
        p = (a[0] + 1,) + ps
        aq = ti[2*q + 1]
        n_in += 1
        if (a, p, aq) in keys:
            n_keysk += 1
            continue
        fo.write(ln)
        n_out += 1
print(f'{out}: in_rows={n_in} excluded_rows={n_keysk} kept_rows={n_out} cert_keys={len(keys)}')
