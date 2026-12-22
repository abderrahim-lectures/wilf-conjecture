"""Bound for q=6, p_5=0, p_1=1 (m_0 = 0): generators at levels 2,3,4 only.

For n>=6 the only negative weight is w_6 = -6, so
   W_0 - rho >= B(s,t,u) := 5n(n-1) - n(s+2t+3u) - 6 N(s,t,u),
   N = s*t + s*u + C(s+1,2) + t*u + C(s+2,3) + C(s+1,2)*t,
where s=p_2, t=p_3, u=p_4, n = 1+s+t+u.
For n<=5 the weights w_5 = n-6 and w_4 = 2n-6 may also be negative; the exact
bound over all feasible (r,excess) pairs is computed by brute force.
"""
from math import comb
from fractions import Fraction

def phi6(n):
    return -comb(n,3) - comb(n+2,4) - comb(n+3,5)

def N_expr(s,t,u):
    return s*t + s*u + comb(s+1,2) + t*u + comb(s+2,3) + comb(s+1,2)*t

def B_large(s,t,u):
    n = 1+s+t+u
    return 5*n*(n-1) - n*(s+2*t+3*u) - 6*N_expr(s,t,u)

def B_exact(s,t,u):
    """exact bound over all feasible (r,excess) multiset types with any negative weight"""
    n = 1+s+t+u
    w = {j: n*(6-j)-6 for j in range(2,7)}
    tot = 5*n*(n-1) - n*(s+2*t+3*u)
    # enumerate (r, excess) multiplicities of multiset with c1,c2,c3 counts of levels 2,3,4
    # generating function: prod_{eps=1,2,3} (1 - x y^eps)^{-p_eps}
    from collections import defaultdict
    dp = {(0,0): 1}
    for eps, cnt in [(1,s),(2,t),(3,u)]:
        ndp = defaultdict(int)
        for (r,ss), v in dp.items():
            for k in range(0, 8):
                if k>0 and cnt==0: break
                ways = comb(cnt+k-1,k) if k>0 else 1
                ndp[(r+k, ss+eps*k)] += v*ways
        dp = ndp
    for (r,ss), cnt in dp.items():
        if r < 2 or r > 6 or ss > 5: continue
        if 2*r + ss < 7 or r + ss > 7: continue
        Lmax = min(6, 2*r - 1 + ss)
        ww = w[Lmax]
        if ww < 0:
            tot += ww*cnt
    return tot

if __name__ == "__main__":
    print("n   min_slack(n>=6 formula)  argmin      |  exact-bound min slack, argmin")
    for n in range(1, 21):
        best=None; bestE=None
        for s in range(0,n):
            for t in range(0,n-s):
                u = n-1-s-t
                if u < 0: continue
                b = B_large(s,t,u) if n>=6 else None
                if n>=6:
                    sl = b - phi6(n)
                    if best is None or sl<best[0]: best=(sl,s,t,u,b)
                be = B_exact(s,t,u); sle = be - phi6(n)
                if bestE is None or sle<bestE[0]: bestE=(sle,s,t,u,be)
        print(f"{n:2d}  {best if best else '-'}   | {bestE}")
    # asymptotics: for n>=15 show 5n(n-1) - n*3(n-1) - 6*(2*C(n+1,3)) >= phi6(n)
    print("\nanalytic check n>=15: 2n(n-1) - 2(n+1)n(n-1) >= phi6(n)?")
    for n in range(10, 26):
        lhs = 2*n*(n-1) - 2*(n+1)*n*(n-1)
        print(f"  n={n:2d} lhs={lhs:8d} phi6={phi6(n):8d} ok={lhs>=phi6(n)}")
