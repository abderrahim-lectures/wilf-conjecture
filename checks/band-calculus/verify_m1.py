#!/usr/bin/env python3
"""Exact checks for the accepted m1 bound-calculus results."""
import json, os, sys
from math import comb
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Phi, Bfun, Lfun, Lterm

def Cq(q, n):
    return n * n - comb(n + q - 1, q - 1)

def Rq(q, n):
    return min((q - k) * (n - comb(n + k - 1, k)) for k in range(3, q + 1))

def G(q, n, s):
    return n * (comb(n + s, s) - 1) - s * comb(n + q - s - 1, n - 1)

def main():
    out = {}
    # reduced single-sum formula
    cnt = 0
    for q in range(4, 61):
        for n in range(1, 61):
            s = (q - 2) // 2
            assert min(G(q, n, i) for i in range(s + 1)) == Lfun(q, n), (q, n)
            cnt += 1
    out['reduced_single_sum'] = {'checked': cnt, 'failures': 0}
    # difference identity for E_k
    cnt = 0
    for q in range(4, 41):
        for n in range(2, 31):
            for k in range(1, q):
                Hk = comb(n + k - 1, k)
                Hk1 = comb(n + k, k + 1)
                lhs = (q - k) * (n * n - Hk) - (q - k - 1) * (n * n - Hk1)
                Ek = Fraction(Hk * (n * (k + 1) - q * (n - 1)), k + 1)
                assert lhs == n * n - Ek
                cnt += 1
    out['E_k_difference'] = {'checked': cnt, 'failures': 0}
    # n=2 and n=3 closed forms
    for q in range(4, 201):
        assert Lfun(q, 2) == -((q - 2) ** 2 // 8)
        assert Bfun(q, 2) == -((q - 3) ** 2 // 4)
        assert Rq(q, 2) == -((q - 1) ** 2 // 4)
    for q in range(4, 301):
        m, r = divmod(q, 4)
        vals = [-(m * (8*m*m + 3*m - 9)) // 2,
                -(m * (8*m*m + 9*m - 5)) // 2,
                -(m * (8*m*m + 15*m + 1)) // 2,
                -(m * (8*m*m + 21*m + 9)) // 2]
        assert Lfun(q, 3) == vals[r], (q, Lfun(q, 3), vals[r])
    out['n2_n3_formulas'] = {'q_max_n2': 200, 'q_max_n3': 300, 'failures': 0}
    # comparison chain and equality criteria
    counts = {'B_eq_Phi': 0, 'L_eq_Phi': 0, 'B_eq_L': 0, 'R_eq_B': 0}
    for q in range(4, 61):
        for n in range(1, 61):
            C, R, B, L, P = Cq(q, n), Rq(q, n), Bfun(q, n), Lfun(q, n), Phi(q, n)
            if q >= 5:
                assert C < R <= B <= L <= P, (q, n, C, R, B, L, P)
            else:
                assert C < B <= L <= P and R <= B, (q, n)
            assert (R == B) == (n == 1)
            assert (B == P) == (q <= 6 or n == 1 or n >= q)
            assert (L == P) == (q <= 7 or n == 1 or n >= q or (q, n) in [(8, 2), (8, 7)])
            assert (B == L) == (q <= 6 or n == 1 or n >= q)
            counts['B_eq_Phi'] += (B == P)
            counts['L_eq_Phi'] += (L == P)
            counts['B_eq_L'] += (B == L)
            counts['R_eq_B'] += (R == B)
    out['comparison_chain'] = {'grid': '4<=q<=60,1<=n<=60',
                               'counts': counts, 'failures': 0}
    # strict monotonicity in q
    for n in range(2, 31):
        for q in range(4, 60):
            assert Phi(q + 1, n) < Phi(q, n)
            assert Cq(q + 1, n) < Cq(q, n)
            assert Lfun(q + 1, n) < Lfun(q, n)
            assert Bfun(q + 1, n) < Bfun(q, n)
            assert Rq(q + 1, n) < Rq(q, n)
    out['strict_monotonicity_q'] = {'q_max': 60, 'n_max': 30, 'failures': 0}
    # M values
    Mvals = {(8,3):2,(8,4):8,(8,5):15,(8,6):6,(8,7):0,(8,8):0,(12,5):562,(14,4):412,(20,3):314}
    for (q,n),v in Mvals.items():
        assert Phi(q,n)-Lfun(q,n) == v
    out['M_values'] = {f'{q},{n}': v for (q,n),v in Mvals.items()}
    out['status']='PASS'
    here=os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here,'cert_m1.json'),'w') as f:
        json.dump(out,f,indent=1,sort_keys=True)
    print(json.dumps(out,indent=1,sort_keys=True))
    print('M1 BOUND-CALCULUS RESULTS: PASS')

if __name__=='__main__':
    main()
