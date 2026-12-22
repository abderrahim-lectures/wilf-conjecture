#!/usr/bin/env python3
"""Arc-aware per-rho pair-count bound for q=9 p_q=1 formal hits, v2.

Improves filter_bound.compute_bounds by capping the aggregate LL/HH
contributions by the total number of region-eligible pairs.

Setup: r* = m-1-rho, L=[1,r*], H=[r*+1,m-1].  Exact kappa case analysis
(verified exhaustively against sat_realise.kappa):
  LL: kappa=0 if r+s<=r*, else 1
  LH: kappa=0
  HH: write r=r*+a, s=r*+b (a,b in [1,rho]); kappa=-1 if a+b<=rho+1,
      else 0.
Potential equality pairs for a level-9 target satisfy l_r+l_s+kappa=9.
Their count is at most:
  LL, u+v=8,  r+s>=r*+1 : cap A_hi(r*)  = #LL pairs with sum>=r*+1
  LL, u+v=9,  r+s<=r*   : cap A_lo(r*)  = #LL pairs with sum<=r*
  LH, u+v=9             : sum_{u+v=9} (l_u h_v + h_u l_v)  (u<v), l_u h_u (u=v)
  HH, u+v=9,  a+b>=rho+2: cap B_hi(rho) = #HH pairs with a+b>=rho+2
  HH, u+v=10, a+b<=rho+1: cap B_lo(rho) = #HH pairs with a+b<=rho+1
Each bound is exact integer arithmetic; max over h with h_1=0, 0<=h_u<=n_u,
sum h=rho is computed by enumerating h_2..h_8 (h_9 determined).
"""
import itertools

def mult(x, y):
    if x <= 0 or y <= 0:
        return 0
    return x * y if x != y else x * (x + 1) // 2

def level_counts(lam, alpha_q):
    n = {u: 0 for u in range(1, 10)}
    for d, mu in lam.items():
        n[9 - d] += mu
    n[9] += alpha_q + 1
    return n

def region_caps(rstar, rho):
    # A_lo: unordered pairs 1<=a<=b<=rstar with a+b<=rstar
    p = rstar // 2
    A_lo = sum(rstar - 2 * a + 1 for a in range(1, p + 1))
    A_tot = rstar * (rstar + 1) // 2
    A_hi = A_tot - A_lo
    # B_lo: unordered pairs 1<=a<=b<=rho with a+b<=rho+1
    p2 = (rho + 1) // 2
    B_lo = sum(rho + 2 - 2 * a for a in range(1, p2 + 1))
    B_tot = rho * (rho + 1) // 2
    B_hi = B_tot - B_lo
    return A_lo, A_hi, B_lo, B_hi

def bounds_v2(n, maxrho):
    n9 = n[9]
    out = []
    for rho in range(maxrho + 1):
        rstar = None  # not needed for n; caps need m = (m-1)+1; caller passes m via maxrho? recompute below
        out.append(None)
    return out

def compute_bounds_v2(n, m):
    """n: dict level->count; m fixed.  Returns list N[rho] for rho=0..m-2."""
    n9 = n[9]
    n1 = n[1]
    m1 = m - 1
    # precompute for each rho the caps and max over h
    out = []
    # enumerate h2..h8 once: list of (s, tuple, l_tuple, h_tuple)
    combos = []
    ranges = [range(n[u] + 1) for u in range(2, 9)]
    for hs in itertools.product(*ranges):
        s = sum(hs)
        h = (0,) + hs + (0,)  # h[1..9], h9=0 placeholder
        combos.append((s, hs))
    for rho in range(0, m1):
        rstar = m1 - rho
        A_lo, A_hi, B_lo, B_hi = region_caps(rstar, rho)
        best = -1
        for s, hs in combos:
            h9 = rho - s
            if h9 < 0 or h9 > n9:
                continue
            h2, h3, h4, h5, h6, h7, h8 = hs
            l1, l2, l3, l4, l5, l6, l7 = (n1, n[2] - h2, n[3] - h3, n[4] - h4,
                                           n[5] - h5, n[6] - h6, n[7] - h7)
            # LL u+v=8 κ=1 contribution <= min(sum_{u+v=8} mult(l_u,l_v), A_hi)
            LL8 = mult(l1, l7) + mult(l2, l6) + mult(l3, l5) + mult(l4, l4)
            # LL u+v=9 κ=0 contribution <= min(mult(l1,l8)+mult(l2,l7)+mult(l3,l6)+mult(l4,l5), A_lo)
            l8 = n[8] - h8
            LL9 = mult(l1, l8) + mult(l2, l7) + mult(l3, l6) + mult(l4, l5)
            # LH u+v=9 : sum over u<v (l_u h_v + h_u l_v)  (h1=0)
            LH9 = (l1*h8 + l2*h7 + h2*l7 + l3*h6 + h3*l6 + l4*h5 + h4*l5)
            # HH u+v=9 with a+b>=rho+2 : <= min(sum mult(h_u,h_v), B_hi)
            HH9 = mult(h1 if False else 0, 0) + mult(h2, h7) + mult(h3, h6) + mult(h4, h5)  # (1,8) h1=0
            # HH u+v=10 with a+b<=rho+1 : <= min(sum mult(h_u,h_v), B_lo)
            HH10 = mult(h2, h8) + mult(h3, h7) + mult(h4, h6) + mult(h5, h5)
            val = min(LL8, A_hi) + min(LL9, A_lo) + LH9 + min(HH9, B_hi) + min(HH10, B_lo)
            if val > best:
                best = val
        out.append(best)
    return out
