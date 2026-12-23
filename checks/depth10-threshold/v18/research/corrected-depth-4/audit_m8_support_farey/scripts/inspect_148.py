#!/usr/bin/env python3
"""Reproduce the 148 open non-concentrated profiles (n>=3) from
certs/q7_12_partial_certs.jsonl.gz and inspect their certified bounds."""
import sys, os, json, gzip
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model, profile_cache, cells, solve_float
from h_farey import H_cell

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
path = os.path.join(HERE, 'certs', 'q7_12_partial_certs.jsonl.gz')

def main():
    recs = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            recs.append(json.loads(line))
    exc = [r for r in recs if not r['proved_H'] and r['n'] >= 3]
    print("total records", len(recs), "exceptions n>=3:", len(exc))
    # verify H values exact
    Hcache = {}
    for r in exc:
        key = (r['q'], r['n'])
        if key not in Hcache:
            Hcache[key] = H_cell(*key)[0]
        assert r['H'] == Hcache[key], (key, r['H'], Hcache[key])
    print("all H values reproduced from H_cell")
    out = []
    for r in exc:
        q, n, p, H = r['q'], r['n'], r['p'], r['H']
        # support = 1 + max j with p_j > 0
        sup = 1 + max(j for j in range(1, q) if p[j-1] > 0)
        out.append(dict(q=q, n=n, p=p, H=H, Lp=r['Lp'], lb=r['lb'], support=sup))
    out.sort(key=lambda z: (z['q'], z['n'], z['p']))
    json.dump(out, open(os.path.join(HERE, 'work', 'exceptions_148.json'), 'w'))
    from collections import Counter
    c = Counter((z['q'], z['n']) for z in out)
    cs = Counter(z['support'] for z in out)
    print("by (q,n):", sorted(c.items()))
    print("by support:", sorted(cs.items()))
    for z in out:
        lb = F(*z['lb'])
        print(f"q={z['q']:2d} n={z['n']} p={z['p']} H={z['H']} Lp={z['Lp']} lb={z['lb']} gap={lb - z['H']} sup={z['support']}")

if __name__ == '__main__':
    main()
