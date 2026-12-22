#!/usr/bin/env python3
"""Exact arithmetic checks for the q=11,12 assembly (integers only)."""
from math import comb
from fractions import Fraction as F

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def B_k(q, n):
    vals = [(q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1)]
    mn = min(vals)
    return mn, [k + 1 for k, v in enumerate(vals) if v == mn]

def profiles_count(n, q):
    # p_1+...+p_{q-2}=n, p_1>=1
    return comb(n + q - 4, q - 3)

if __name__ == '__main__':
    for q in (11, 12):
        print('q=%d B_q table:' % q)
        for n in range(1, 13):
            b, ks = B_k(q, n)
            phi = Phi(q, n)
            assert Bfun(q, n) == b
            # criterion B=Phi iff n>=q (for n=1 also equality)
            if n >= q or n == 1:
                assert b == phi, (q, n, b, phi)
            else:
                assert b < phi, (q, n, b, phi)
            print('  n=%2d B=%d Phi=%d shift=%d minimizing k=%s' % (n, b, phi, phi - b, ks))
        # profile counts for residual n ranges
        if q == 11:
            ns = range(7, 12)
        else:
            ns = range(7, 13)
        tot = 0
        for n in ns:
            c = profiles_count(n, q)
            tot += c
            print('  residual profiles q=%d n=%d: C(%d,%d)=%d' % (q, n, n + q - 4, q - 3, c))
        print('  total residual profiles q=%d: %d' % (q, tot))
    # cell counts
    for q in (11, 12):
        bps = sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))
        cells = 2 * (len(bps) - 1)
        print('q=%d Farey breakpoints=%d cells=%d' % (q, len(bps), cells))
    print('EXACT CHECKS PASSED')
