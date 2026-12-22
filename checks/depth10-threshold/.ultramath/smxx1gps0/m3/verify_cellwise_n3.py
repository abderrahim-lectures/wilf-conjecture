#!/usr/bin/env python3
"""Exact verification of cell-wise type-window dual certificates for the
three improving q=10,n=3 profiles (all 56 Farey cells each)."""
import sys, os, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import build_model, check_dual, Lp_of

def cells(q):
    bps = sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))
    out = []
    for i in range(len(bps) - 1):
        out.append((bps[i], bps[i], False))
        out.append((bps[i], bps[i + 1], True))
    return out

def main():
    base = os.path.dirname(os.path.abspath(__file__))
    files = ['cellwise_q10_n3_improved.json', 'cellwise_q10_n4_improved.json']
    q = 10
    allcells = cells(q)
    assert len(allcells) == 56
    for fn in files:
        recs = json.load(open(os.path.join(base, fn)))
        for rec in recs:
            assert rec['q'] == q
            p = tuple(rec['p'])
            m = len(rec['cells'])
            assert m == len(allcells), (p, m)
            seen = set()
            mins = None
            for cr in rec['cells']:
                lam = F(*cr['lam']); mu = F(*cr['mu']); op = cr['op']
                key = (lam, mu, op)
                assert key in set(allcells), key
                assert key not in seen
                seen.add(key)
                model = build_model(p, q, cellwise=True, lam=lam, mu=mu,
                                    open_cell=op)
                lb = check_dual(model, cr['y'], F(*cr['lb']))
                if mins is None or lb < mins:
                    mins = lb
            assert mins == F(str(rec['min'])), (p, mins, rec['min'])
            print(f"profile {p}: cellwise exact min = {mins} "
                  f"(all {m} cells certified)")
    print('CELLWISE q=10 CERTIFICATES VERIFIED')

if __name__ == '__main__':
    main()
