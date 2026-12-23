#!/usr/bin/env python3
"""Arc-aware per-rho pair-count bounds for q=9 p_q=1 formal hits.

kappa case analysis (exhaustively verified against sat_realise.kappa):
with r* = m-1-rho, L=[1,r*], H=[r*+1,m-1]:
  LL (r,s in L): kappa = 0 if r+s<=r* else 1
  LH (one in L, one in H): kappa = 0
  HH (write r=r*+a, s=r*+b, a,b in [1,rho]): kappa = -1 if a+b<=rho+1
      else 0.
A decomposable level-9 Apery residue is the target (r+s mod m) of an
unordered pair of nonzero residues with l_r+l_s+kappa=9; distinct targets
require distinct pairs.  Hence #decomposable level-9 residues <= number of
pairs with l_r+l_s+kappa=9 and r+s not = 0 mod m.

For level counts n_u (u=1..9) and h_u = |R_u cap H|, l_u = n_u - h_u
(h_1 = 0), summing over region types:

  LL, u+v=8, kappa=1:  sum_{u<v,u+v=8} l_u l_v + l_4(l_4+1)/2
  LL, u+v=9, kappa=0:  sum_{u<v,u+v=9} l_u l_v
  LH, u+v=9, kappa=0:  sum_{u<v,u+v=9} (l_u h_v + h_u l_v)
  HH, u+v=9, kappa=0:  sum_{u<v,u+v=9} h_u h_v
  HH, u+v=10,kappa=-1: sum_{u<v,u+v=10} h_u h_v + h_5(h_5+1)/2

(v1 = exact max over h of the uncapped sum; v2 additionally caps the
aggregate LL/LL/HH/HH contributions by the geometry of L x L and H x H.)
All integer arithmetic.
"""
import itertools


def prod(x, y):
    if x <= 0 or y <= 0:
        return 0
    return x * y


def rep(x):
    if x <= 0:
        return 0
    return x * (x + 1) // 2


def level_counts(lam, alpha_q):
    n = {u: 0 for u in range(1, 10)}
    for d, mu in lam.items():
        n[9 - d] += mu
    n[9] += alpha_q + 1
    return n


def _components(n, h):
    """Return (LL8, LL9, LH9, HH9, HH10) for level counts n and H-counts h
    (dict or list h[1..9], h[1]=0)."""
    h2, h3, h4, h5, h6, h7, h8 = h[2], h[3], h[4], h[5], h[6], h[7], h[8]
    l = {u: n[u] - h[u] for u in range(1, 10)}
    LL8 = prod(l[1], l[7]) + prod(l[2], l[6]) + prod(l[3], l[5]) + rep(l[4])
    LL9 = prod(l[1], l[8]) + prod(l[2], l[7]) + prod(l[3], l[6]) + prod(l[4], l[5])
    LH9 = (prod(l[1], h[8]) + prod(h[1], l[8])
           + prod(l[2], h[7]) + prod(h[2], l[7])
           + prod(l[3], h[6]) + prod(h[3], l[6])
           + prod(l[4], h[5]) + prod(h[4], l[5]))
    HH9 = prod(h[2], h[7]) + prod(h[3], h[6]) + prod(h[4], h[5])
    HH10 = prod(h[2], h[8]) + prod(h[3], h[7]) + prod(h[4], h[6]) + rep(h[5])
    return LL8, LL9, LH9, HH9, HH10


def region_caps(rstar, rho):
    A_lo = sum(rstar - 2 * a + 1 for a in range(1, rstar // 2 + 1))
    A_tot = rstar * (rstar + 1) // 2
    A_hi = A_tot - A_lo
    B_lo = sum(rho + 2 - 2 * a for a in range(1, (rho + 1) // 2 + 1))
    B_tot = rho * (rho + 1) // 2
    B_hi = B_tot - B_lo
    return A_lo, A_hi, B_lo, B_hi


def _combos(n):
    ranges = [range(n[u] + 1) for u in range(2, 9)]
    out = []
    for hs in itertools.product(*ranges):
        h = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3], 6: hs[4],
             7: hs[5], 8: hs[6], 9: 0}
        out.append((sum(hs), h))
    return out


def _pareto_combo_table(n):
    """For each s, list of Pareto-maximal component 5-tuples
    (LL8, LL9, LH9, HH9, HH10) among h2..h8 with sum s."""
    n1, n2, n3, n4, n5, n6, n7, n8 = (n[u] for u in range(1, 9))
    table = {}
    for h2 in range(n2 + 1):
        l2 = n2 - h2
        for h3 in range(n3 + 1):
            l3 = n3 - h3
            for h4 in range(n4 + 1):
                l4 = n4 - h4
                r4 = l4 * (l4 + 1) // 2
                for h5 in range(n5 + 1):
                    l5 = n5 - h5
                    hh55 = h5 * (h5 + 1) // 2
                    for h6 in range(n6 + 1):
                        l6 = n6 - h6
                        for h7 in range(n7 + 1):
                            l7 = n7 - h7
                            for h8 in range(n8 + 1):
                                l8 = n8 - h8
                                s = h2 + h3 + h4 + h5 + h6 + h7 + h8
                                LL8 = n1 * l7 + l2 * l6 + l3 * l5 + r4
                                LL9 = n1 * l8 + l2 * l7 + l3 * l6 + l4 * l5
                                LH9 = (n1 * h8 + l2 * h7 + h2 * l7
                                       + l3 * h6 + h3 * l6 + l4 * h5 + h4 * l5)
                                HH9 = h2 * h7 + h3 * h6 + h4 * h5
                                HH10 = h2 * h8 + h3 * h7 + h4 * h6 + hh55
                                table.setdefault(s, []).append(
                                    (LL8, LL9, LH9, HH9, HH10))
    # Pareto pruning
    out = {}
    for s, vals in table.items():
        vals = list(set(vals))
        keep = []
        for v in vals:
            dominated = False
            for u in vals:
                if u is v:
                    continue
                if (u[0] >= v[0] and u[1] >= v[1] and u[2] >= v[2]
                        and u[3] >= v[3] and u[4] >= v[4]
                        and (u[0] > v[0] or u[1] > v[1] or u[2] > v[2]
                             or u[3] > v[3] or u[4] > v[4])):
                    dominated = True
                    break
            if not dominated:
                keep.append(v)
        out[s] = keep
    return out


def compute_bounds(n, m, capped=True):
    """Exact upper bound N[rho] for rho=0..m-2 (v1 if capped=False, v2 if True)."""
    n9 = n[9]
    table = _pareto_combo_table(n)
    smax = max(table) if table else 0
    out = []
    for rho in range(0, m - 1):
        best = -1
        caps = region_caps(m - 1 - rho, rho) if capped else None
        lo = max(0, rho - n9)
        hi = min(rho, smax)
        for s in range(lo, hi + 1):
            for (LL8, LL9, LH9, HH9, HH10) in table.get(s, ()):
                if capped:
                    A_lo, A_hi, B_lo, B_hi = caps
                    val = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                           + min(HH9, B_hi) + min(HH10, B_lo))
                else:
                    val = LL8 + LL9 + LH9 + HH9 + HH10
                if val > best:
                    best = val
        out.append(best)
    return out


def compute_bounds_ref(n, m, capped=True):
    """Slow reference implementation (dict/tuple based) for cross-checks."""
    n9 = n[9]
    combos = []
    for hs in itertools.product(*[range(n[u] + 1) for u in range(2, 9)]):
        h = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3], 6: hs[4],
             7: hs[5], 8: hs[6], 9: 0}
        combos.append((sum(hs), h))
    out = []
    for rho in range(0, m - 1):
        best = -1
        caps = region_caps(m - 1 - rho, rho) if capped else None
        for s, h in combos:
            h9 = rho - s
            if h9 < 0 or h9 > n9:
                continue
            hh = dict(h)
            hh[9] = h9
            LL8, LL9, LH9, HH9, HH10 = _components(n, hh)
            if capped:
                A_lo, A_hi, B_lo, B_hi = caps
                val = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                       + min(HH9, B_hi) + min(HH10, B_lo))
            else:
                val = LL8 + LL9 + LH9 + HH9 + HH10
            if val > best:
                best = val
        out.append(best)
    return out
