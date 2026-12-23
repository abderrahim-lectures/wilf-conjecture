#!/usr/bin/env python3
"""Target-region refined level-9 pair bound (exact integers).

For fixed level counts n_1..n_9 (n_9=alpha_q+1, r*=m-1-rho in L has
level 9), region split L=[1,r*], H=[r*+1,m-1] (|H|=rho), H excludes
level 1.  For an allocation h_u = |R_u cap H| (u=2..9), l_u=n_u-h_u,
count upper bounds P_L, P_H on the number of potential level-9 pairs
whose target residue (r+s mod m) lies in L or H respectively (target 0
is excluded).  Each decomposable level-9 residue needs at least one
potential pair targeting it; hence if the primitive level-9 residue is
in L, l_9-1 <= P_L and h_9 <= P_H; if it is in H, l_9 <= P_L and
h_9-1 <= P_H.  If for every admissible allocation h neither disjunction
holds, the (hit,rho) is not realisable.

Geometry (all pair counts are unordered pairs with repetition, a<=b):
  LL: r,s in [1,r*]; r+s<=r* targets L (kappa 0);
      r*<r+s<m targets H; r+s=m targets 0; r+s>m targets L
      (kappa 1, target r+s-m).
  LH: r in L, s in H; r+s<m targets H; r+s=m targets 0;
      r+s>m targets L.
  HH (a,b in [1,rho]): a+b<=rho+1 is kappa -1;
      a+b>=rho+2 is kappa 0 and always wraps, target in H.
      For kappa -1: target 0 iff a+b=2rho+2-m; H iff a+b<2rho+2-m;
      L iff a+b>2rho+2-m.
All formulas are exact integer counts; validated against brute-force
enumeration of all pairs for small m,rho and on actual q=9 semigroups.
"""
import itertools
from collections import Counter


def region_caps_split(m, rho):
    """Return dict of exact geometric pair counts for (m,rho)."""
    rstar = m - 1 - rho
    # LL pairs r<=s in [1,rstar]
    LL_lo = LL_hi_mid = LL_diag = LL_hi_wrap = 0
    for r in range(1, rstar + 1):
        for s in range(r, rstar + 1):
            sm = r + s
            if sm <= rstar:
                LL_lo += 1
            elif sm < m:
                LL_hi_mid += 1
            elif sm == m:
                LL_diag += 1
            else:
                LL_hi_wrap += 1
    # LH cross pairs r in [1,rstar], s=rstar+a, a in [1,rho]
    LH_mid = LH_diag = LH_wrap = 0
    for r in range(1, rstar + 1):
        for a in range(1, rho + 1):
            sm = r + (rstar + a)
            if sm < m:
                LH_mid += 1
            elif sm == m:
                LH_diag += 1
            else:
                LH_wrap += 1
    # HH pairs a<=b in [1,rho]
    T = 2 * rho + 2 - m  # target 0 line a+b=T; H if a+b<T; L if a+b>T
    HH_low = HH_high = 0
    HH10_H = HH10_L = HH10_0 = 0
    for a in range(1, rho + 1):
        for b in range(a, rho + 1):
            sm = a + b
            if sm <= rho + 1:
                HH_low += 1
                if sm < T:
                    HH10_H += 1
                elif sm == T:
                    HH10_0 += 1
                else:
                    HH10_L += 1
            else:
                HH_high += 1
    return dict(LL_lo=LL_lo, LL_hi_mid=LL_hi_mid, LL_diag=LL_diag,
                LL_hi_wrap=LL_hi_wrap, LL_hi=LL_hi_mid + LL_diag + LL_hi_wrap,
                LH_mid=LH_mid, LH_diag=LH_diag, LH_wrap=LH_wrap,
                HH_low=HH_low, HH_high=HH_high,
                HH10_H=HH10_H, HH10_L=HH10_L, HH10_0=HH10_0)


def prod(x, y):
    return x * y if x > 0 and y > 0 else 0


def rep(x):
    return x * (x + 1) // 2 if x > 0 else 0


def raw_components(n, h):
    l = {u: n[u] - h[u] for u in range(1, 10)}
    LL8 = prod(l[1], l[7]) + prod(l[2], l[6]) + prod(l[3], l[5]) + rep(l[4])
    LL9 = prod(l[1], l[8]) + prod(l[2], l[7]) + prod(l[3], l[6]) + prod(l[4], l[5])
    LH9 = sum(prod(l[u], h[9 - u]) for u in range(1, 9))
    HH9 = prod(h[2], h[7]) + prod(h[3], h[6]) + prod(h[4], h[5])
    HH10 = prod(h[2], h[8]) + prod(h[3], h[7]) + prod(h[4], h[6]) + rep(h[5])
    return l, LL8, LL9, LH9, HH9, HH10


def region_pair_bounds(n, h, caps, n9=None):
    """Upper bounds (P_L, P_H) on potential level-9 pairs targeting L/H."""
    if n9 is None:
        n9 = n[9]
    l, LL8, LL9, LH9, HH9, HH10 = raw_components(n, h)
    c = caps
    PL = (min(LL8, c['LL_hi_wrap']) + min(LL9, c['LL_lo'])
          + min(LH9, c['LH_wrap']) + min(HH10, c['HH10_L']))
    PH = (min(LL8, c['LL_hi_mid'])
          + min(LH9, c['LH_mid'])
          + min(HH9, c['HH_high'])
          + min(HH10, c['HH10_H']))
    return PL, PH


def allocation_ok(n, h, caps, n9=None):
    if n9 is None:
        n9 = n[9]
    h9 = h[9]
    l9 = n9 - h9
    if l9 < 1 or h9 < 0:
        return False
    PL, PH = region_pair_bounds(n, h, caps, n9)
    # primitive in L: l9-1 targets in L, h9 in H
    if PL >= l9 - 1 and PH >= h9:
        return True
    # primitive in H: l9 targets in L, h9-1 in H (requires h9>=1)
    if h9 >= 1 and PL >= l9 and PH >= h9 - 1:
        return True
    return False


def region_filter_kill(n, m, rho, caps_cache=None):
    """True if every admissible allocation fails the region capacity test."""
    key = (m, rho)
    if caps_cache is not None and key in caps_cache:
        caps = caps_cache[key]
    else:
        caps = region_caps_split(m, rho)
        if caps_cache is not None:
            caps_cache[key] = caps
    n9 = n[9]
    rstar = m - 1 - rho
    # enumerate h2..h8; h9=rho-sum, 0<=h9<=n9-1
    ranges = [range(n[u] + 1) for u in range(2, 9)]
    for hs in itertools.product(*ranges):
        s = sum(hs)
        h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        h = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
             6: hs[4], 7: hs[5], 8: hs[6], 9: h9}
        if allocation_ok(n, h, caps, n9):
            return False
    return True
