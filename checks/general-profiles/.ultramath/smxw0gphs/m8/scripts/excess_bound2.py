"""Improved multiset-excess bound for q=6, p_5=0.
Unconditional constraints on a multiset M (size r, excess s=sum(level-1)):
   r>=2, s<=5, 2r+s>=7, r+s<=7.
Level in [max(r,1+s), min(6, 2r-1+s)].  Weight w_j = 5n-6-n(j-1).
"""
from math import comb
from collections import defaultdict

def multiset_counts(p):
    dp = {(0,0): 1}
    for eps, cnt in enumerate(p):
        ndp = defaultdict(int)
        for (r,s), v in dp.items():
            for k in range(0, 8):
                if k > 0 and cnt == 0: break
                ways = comb(cnt + k - 1, k) if k > 0 else 1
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
        if r < 2 or r > 6 or s > 5: continue
        if 2*r + s < 7 or r + s > 7: continue
        Lmax = min(6, 2*r - 1 + s)
        w = 5*n - 6 - n*(Lmax - 1)
        if w < 0:
            extra += w*cnt
    return tot + extra

def phi6(n):
    return -comb(n,3) - comb(n+2,4) - comb(n+3,5)

if __name__ == "__main__":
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
