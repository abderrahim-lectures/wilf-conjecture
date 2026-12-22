#!/usr/bin/env python3
"""Exact verification of all support-{1,2} W_0<0 witnesses and the q=7 family.

Every assertion uses Python integers only (no floating point).
Run: python3 src/verify_all.py
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_witness import verify
from math import comb

# (m, c, generators)
WITNESSES = [
    # minimal multiplicity found: q=7, n=3, p=(1,2,0^4), rho=0, W0=-1
    (14, 98, [14, 36, 37]),
    # q=7 family b=2, m=26 (base-4 construction)
    (26, 182, [26, 66, 69]),
    # q=7 family b=3, m=98
    (98, 686, [98, 246, 249, 261]),
    # q=7 family b=4, m=386
    (386, 2702, [386, 966, 969, 981, 1029]),
    # q=10 witness
    (80, 800, [80, 215, 216]),
    # q=11 witness
    (36, 396, [36, 85, 86]),
    # q=12 witness
    (41, 492, [41, 103, 106]),
    # q=14 witness
    (44, 600, [44, 106, 107]),
]

def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def main():
    rows = []
    for (m, c, gens) in WITNESSES:
        r = verify(m, gens, c)
        assert r['support12'], (m, c, gens, r['p'])
        assert r['W0'] < 0, (m, c, gens, r['W0'])
        B = Bfun(r['q'], r['n'])
        assert r['W0'] >= B, ("does not contradict W0>=B_q(n)", r['W0'], B)
        # formula checks
        D = r['m'] - r['n'] - r['p_q']
        E = sum((r['q'] - i) * r['alpha'][i] for i in range(1, r['q']))
        assert r['W0'] == r['rho'] + r['n'] * E - r['q'] * D
        assert r['W0'] == r['n'] * r['L'] - r['c'] + r['q'] * r['p_q']
        rows.append((r['q'], r['m'], r['c'], r['rho'], r['n'], tuple(r['p'][1:r['q']]),
                     r['L'], r['p_q'], r['d_q'], E, D, r['W0'], B, r['W']))
        print(f"q={r['q']} m={r['m']} c={r['c']} rho={r['rho']} n={r['n']} "
              f"p={tuple(r['p'][1:r['q']])} |L|={r['L']} p_q={r['p_q']} d_q={r['d_q']} "
              f"E={E} D={D} W0={r['W0']} B_q(n)={B} W={r['W']}")
    # Family check: q=7, b=2,3,4 with m = 2*ceil(3*4^(b-1))+2 (even, >6*4^(b-1))
    for b in [2, 3, 4]:
        m = 2 * ((3 * 4 ** (b - 1)) + 1)
        gens = [m] + [2 * m + m // 2 + 4 ** (t - 1) for t in range(1, b + 1)]
        r = verify(m, gens, 7 * m)
        assert r['support12'] and r['q'] == 7 and r['n'] == b + 1
        assert r['W0'] == -comb(b + 1, 3)
        assert r['alpha'][2] == b and r['alpha'][5] == comb(b + 1, 2)
        D = r['m'] - r['n'] - r['p_q']
        E = sum((7 - i) * r['alpha'][i] for i in range(1, 7))
        assert E == b * b + 6 * b
        assert D == comb(b + 1, 2) + comb(b + 2, 3)
        print(f"FAMILY b={b} m={m} q=7 n={r['n']} alpha={r['alpha']} W0={r['W0']} "
              f"=-C(b+1,3)={-comb(b+1,3)}")
    print("ALL EXACT CHECKS PASSED")

if __name__ == "__main__":
    main()
