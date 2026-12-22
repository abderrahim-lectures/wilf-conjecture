"""Exact verification for the n=2 theorem at q=7.

Formula (proved): for S = <m,x> U [c,inf) with n=|P cap L|=2, x in I_u (1<=u<=6), c=7m-rho:
  slack := W0 - Phi_7(2) = 17 - 2u + rho + sum_{k=2}^{K} (7 - 2*floor((k x + rho)/m)),
  K = min(m/gcd(m,x) - 1, floor((c + m - 1)/x)),
and the decomposable Apery elements are exactly {k x : 2 <= k <= K}.
"""
from fractions import Fraction as F
from math import gcd
from n2 import build_n2

def formula(m, rho, x, u):
    c = 7*m - rho
    d = gcd(m, x)
    K = min(m//d - 1, (c + m - 1)//x)
    s = 17 - 2*u + rho
    levs = []
    for k in range(2, K+1):
        ell = (k*x + rho)//m
        levs.append(ell)
        s += 7 - 2*ell
    return s, K, tuple(levs)

def check_exhaustive(mmax=60):
    bad = 0; cnt = 0; mins = {}
    for m in range(3, mmax+1):
        for u in range(1, 7):
            lo = max(m+1, u*m - (m-1))
            hi = (u+1)*m
            for x in range(lo, hi):
                for rho in range(0, m):
                    c = 7*m - rho
                    S = build_n2(m, x, c)
                    if S is None or S.q != 7 or S.n != 2: continue
                    prof = S.profile()
                    tp = tuple([2 if u == 1 else 1] + [0]*4 + ([1] if u >= 2 else [])) if u >= 2 else (2,0,0,0,0,0)
                    tp = tuple(v for v in (([2]+[0]*5) if u == 1 else ([1]+[0]*(u-2)+[1]+[0]*(6-u))))
                    if prof != tp: continue
                    s, K, levs = formula(m, rho, x, u)
                    assert s == S.slack, (m, x, c, u, s, S.slack, levs)
                    cnt += 1
                    mins[u] = min(mins.get(u, 10**9), s)
                    if s < 0: bad += 1
    return cnt, bad, mins

if __name__ == '__main__':
    cnt, bad, mins = check_exhaustive(46)
    print("n=2, q=7: checked", cnt, "semigroups, violations:", bad)
    print("min slack by u:", dict(sorted(mins.items())))
