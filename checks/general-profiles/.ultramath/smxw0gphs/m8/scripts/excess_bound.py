"""Multiset-excess lower bound for q=6 general profiles (p_5=0).

Identity: W0 - rho = 5n(n-1) - n*sigma' + (5n-6) D - n J
  sigma' = p2 + 2 p3 + 3 p4   (total excess of B = (P∩L)\{m})
  D = # decomposable Apery elements (levels 2..6), J = sum(level(x)-1).
Each decomposable x in Ap has a representation as a multiset M of B (size r>=2)
with excess s(M) <= 5, level(x) in [max(r,1+s), min(6, 2r-1+s)], and x -> M injective.
Lower bound: drop nonnegative-weight multisets, use max possible level for negative ones.
"""
from math import comb
from functools import lru_cache
import itertools

def multiset_counts(p):
    """p = (m0,m1,m2,m3) counts of B elements with excess 0,1,2,3.
    Returns dict (r,s) -> number of multisets of size r with excess s."""
    # generating function prod_i (1 - x y^i)^{-m_i}
    # DP over types
    from collections import defaultdict
    dp = {(0,0): 1}
    for eps, cnt in enumerate(p):
        ndp = defaultdict(int)
        for (r,s), v in dp.items():
            # choose k copies from cnt elements: C(cnt+k-1, k)
            for k in range(0, 9):
                if cnt == 0 and k > 0: break
                ways = comb(cnt + k - 1, k) if k > 0 else 1
                if ways == 0: continue
                ndp[(r+k, s+eps*k)] += v*ways
        dp = ndp
    return dp

def bound_q6(p):
    m0,m1,m2,m3 = p
    n = m0+m1+m2+m3+1
    sig = m1 + 2*m2 + 3*m3
    dp = multiset_counts(p)
    tot = 5*n*(n-1) - n*sig
    extra = 0
    for (r,s), cnt in dp.items():
        if r < 2 or s > 5 or r > 6: continue
        Lmax = min(6, 2*r - 1 + s)
        w = 5*n - 6 - n*(Lmax - 1)
        if w < 0:
            extra += w*cnt
    return tot + extra

def phi6(n):
    return -comb(n,3) - comb(n+2,4) - comb(n+3,5)

if __name__ == "__main__":
    worst = []
    for n in range(1, 16):
        best = None
        for m0 in range(0, n):
            for m1 in range(0, n-m0):
                for m2 in range(0, n-m0-m1):
                    m3 = n-1-m0-m1-m2
                    p = (m0,m1,m2,m3)
                    b = bound_q6(p)
                    slack = b - phi6(n)
                    if best is None or slack < best[0]:
                        best = (slack, p, b)
        print(f"n={n:2d} min bound-slack={best[0]:8d} at p={best[1]} bound={best[2]} phi={phi6(n)}")
