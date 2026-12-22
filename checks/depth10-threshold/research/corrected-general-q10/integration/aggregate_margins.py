#!/usr/bin/env python3
"""Aggregate per-n certified margins mu(n) = min lb(W_0 - B_10(n)) and run the
exact top-layer propagation check for p_9>0 -> p_9=0 at q=10.

Usage: python3 aggregate_margins.py MARGINS1.json MARGINS2.json ...
Each file maps n -> [num, den] as written by audit_q10.py --margins-out.
"""
import sys, json
from fractions import Fraction as F
from math import comb

def Phi(n, q=10): return n*n - comb(n+q-2, q-1)
def Bfun(n, q=10): return min((q-k)*(n*n-comb(n+k-1, k)) for k in range(1, q+1))

def main():
    margins = {1: F(0), 2: F(0) - Bfun(2)}
    for path in sys.argv[1:]:
        d = json.load(open(path))
        for k, v in d.items():
            n = int(k); val = F(v[0], v[1])
            if n not in margins or val < margins[n]:
                margins[n] = val
    print('aggregated certified margins mu(n) = min lb(W_0 - B_10(n)):')
    for n in sorted(margins):
        print('  n=%2d: %s = %.6f' % (n, margins[n], float(margins[n])))
    ok = True
    print('propagation requirements for n = nU + p <= 10:')
    req = {}
    for n in range(2, 11):
        for p in range(1, n):
            nU = n - p
            r = F(Bfun(n) - Bfun(nU) - Phi(n) + Phi(nU)) - F(p*(3*p+1), 2)
            if nU not in req or r > req[nU]:
                req[nU] = r
    for nU in sorted(req):
        have = margins.get(nU)
        status = 'OK' if (have is not None and have >= req[nU]) else ('FAIL' if have is not None else 'no margin')
        print('  nU=%2d: need mu >= %s   have %s   [%s]' % (nU, req[nU], have, status))
        if have is None or have < req[nU]:
            if req[nU] > -1:   # only non-trivial requirements matter
                ok = False
    if ok:
        print('TOP-LAYER PROPAGATION (p_9>0 -> p_9=0) CHECK PASSED for n <= 10')
    else:
        print('TOP-LAYER PROPAGATION FAILS (some positive requirement unmet)')
    # what propagation already covers for n >= 11 from these margins
    print('for n >= 11 (B_10(n)=Phi_10(n)) the condition is mu(nU) - (Phi_10(nU)-B_10(nU)) + p(3p+1)/2 >= 0:')
    gaps = {nU: Phi(nU) - Bfun(nU) for nU in range(1, 11)}
    for nU in range(1, 10):
        have = margins.get(nU)
        if have is None: continue
        need = gaps[nU] - have
        # smallest p with p(3p+1)/2 >= need
        p = 1
        while F(p*(3*p+1), 2) < need:
            p += 1
        print('  nU=%d: gap=%d, mu-%s -> propagation holds iff p_9 >= %d' % (nU, gaps[nU], have, p))

if __name__ == '__main__':
    main()
