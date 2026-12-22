#!/usr/bin/env python3
"""Compress the margin table to a per-(q,n) effective cutoff J_eff(q,n).

Since the set {J' < J_min(q,n) : M(q,n,J') < 0} is a down-set {2,...,J_eff-1}
(verified), the residual list after the cap table + margin propagation is exactly
the set of depth-q profiles with J_max < J_eff(q,n), of size C(n+J_eff-3,J_eff-2)-1.
"""
import sys, json, hashlib
from fractions import Fraction as F
from math import comb
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from chain_cap import Jmin

def main():
    tab = json.load(open('out/margin_table.json'))
    out = {}
    for qs, row in tab.items():
        q = int(qs)
        out[qs] = {}
        for ns, cells in row.items():
            n = int(ns)
            Jm = Jmin(q, n)
            unc = sorted(int(j) for j, f in cells.items()
                         if F(f[0], f[1]) < 0 and int(j) < Jm)
            if unc:
                assert unc == list(range(2, unc[-1] + 1)), (q, n, unc)
                Jeff = unc[-1] + 1
            else:
                Jeff = 2
            before = (comb(n + Jm - 3, Jm - 2) - 1) if Jm > 2 else 0
            after = (comb(n + Jeff - 3, Jeff - 2) - 1) if Jeff > 2 else 0
            out[qs][ns] = [Jm, Jeff, before, after]
    json.dump(out, open('out/margin_J_eff.json', 'w'))
    print('SHA256', hashlib.sha256(open('out/margin_J_eff.json', 'rb').read()).hexdigest(),
          'out/margin_J_eff.json')
    for qs in ('23', '24', '25', '26'):
        print('q=%s  sum resid before=%d  after=%d' % (
            qs, sum(v[2] for v in out[qs].values()), sum(v[3] for v in out[qs].values())))

if __name__ == '__main__':
    main()
