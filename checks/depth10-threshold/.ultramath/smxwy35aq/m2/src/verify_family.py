#!/usr/bin/env python3
"""Exact structural verifier for the explicit q=7 family.

For even m > 6*4^(b-1), b>=2, put a_t=4^(t-1), i_t=m/2+a_t,
w_t=2m+i_t, and S_{b,m} = <m, w_1,...,w_b> U [7m, inf).
This script checks, with Python integers only, the finite structural
conditions used in the proof:
  * all 1-, 2-, 3-fold multiset sums of the a_t are distinct (base-4 digits)
  * the residues i_t, 2-sum residues, 3-sum residues are pairwise distinct mod m
  * 2-sum values lie in [5m,6m) (level 5), 3-sum values in [7m,8m) (level 7)
  * 4-fold sums exceed 8m = c+m
and then verifies the full witness from the definitions.
"""
import sys, os
from itertools import combinations_with_replacement
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_witness import verify

def check_family(b, m):
    assert b >= 2 and m % 2 == 0 and m > 6 * 4 ** (b - 1), (b, m)
    a = [4 ** (t - 1) for t in range(1, b + 1)]
    # distinct multiset sums of sizes 0,1,2,3 (base-4 digit sum argument)
    sums = {}
    for r in range(0, 4):
        for idx in combinations_with_replacement(range(b), r):
            val = sum(a[t] for t in idx)
            # digit-sum / base-4 expansion identifies multiset; check injectivity within each r
            key = (r, val)
            assert key not in sums
            sums[key] = idx
    # different sizes have different digit sums so cannot collide as integers
    for r1 in range(4):
        for r2 in range(r1 + 1, 4):
            s1 = {sum(a[t] for t in idx) for idx in combinations_with_replacement(range(b), r1)}
            s2 = {sum(a[t] for t in idx) for idx in combinations_with_replacement(range(b), r2)}
            assert not (s1 & s2), (b, m, r1, r2, s1 & s2)
    # modular residues: 0, i_t, 2-sums (as a_u+a_v < m), 3-sums (m/2 + a_u+a_v+a_w < m)
    res0 = {0}
    res1 = {m // 2 + t for t in a}
    s2 = [sum(a[t] for t in idx) for idx in combinations_with_replacement(range(b), 2)]
    s3 = [sum(a[t] for t in idx) for idx in combinations_with_replacement(range(b), 3)]
    assert max(s2) < m, "2-sum carry too large"
    assert max(s3) < m // 2, "3-sum carry too large"
    res2 = set(s2)
    res3 = {m // 2 + v for v in s3}
    for R in (res1, res2, res3):
        assert len(R) == len(list(R))
    assert len(res1) == b and len(res2) == comb(b + 1, 2) and len(res3) == comb(b + 2, 3)
    assert len(res0 | res1 | res2 | res3) == 1 + b + comb(b + 1, 2) + comb(b + 2, 3)
    # levels and value ranges
    w = [2 * m + i for i in res1]
    assert all(2 * m <= x < 3 * m for x in w)  # level 2
    for idx in combinations_with_replacement(range(b), 2):
        val = w[idx[0]] + w[idx[1]]
        assert 5 * m <= val < 6 * m  # level 5
    for idx in combinations_with_replacement(range(b), 3):
        val = w[idx[0]] + w[idx[1]] + w[idx[2]]
        assert 7 * m <= val < 8 * m  # level 7
    assert 4 * min(w) >= 10 * m > 8 * m  # 4-sums cannot be Apery
    # full from-definitions verification
    gens = [m] + w
    r = verify(m, gens, 7 * m)
    assert r['support12'] and r['q'] == 7 and r['n'] == b + 1
    assert r['alpha'][2] == b
    assert r['alpha'][5] == comb(b + 1, 2)
    assert r['alpha'][7] == m - 1 - b - comb(b + 1, 2)
    assert r['d_q'] == b + 1 + comb(b + 1, 2) + comb(b + 2, 3)
    assert r['alpha'][7] - comb(b + 2, 3) == r['p_q'] >= 0
    E = sum((7 - i) * r['alpha'][i] for i in range(1, 7))
    D = r['m'] - r['n'] - r['p_q']
    assert E == b * b + 6 * b
    assert D == comb(b + 1, 2) + comb(b + 2, 3)
    assert r['W0'] == -comb(b + 1, 3)
    print(f"b={b} m={m}: alpha={r['alpha']} E={E} D={D} p_q={r['p_q']} W0={r['W0']} = -C(b+1,3)")
    return r

if __name__ == "__main__":
    for b in range(2, 6):
        m = 2 * (3 * 4 ** (b - 1) + 1)
        check_family(b, m)
    # also the minimal-m q=7 witness, verified separately (not of base-4 form)
    r = verify(14, [14, 36, 37], 98)
    assert r['support12'] and r['W0'] == -1
    print("q=7 minimal-m witness m=14 W0=-1 verified")
    print("FAMILY STRUCTURE CHECKS PASSED")
