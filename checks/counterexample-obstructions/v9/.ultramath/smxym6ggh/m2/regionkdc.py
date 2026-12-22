#!/usr/bin/env python3
"""Region-refined Kneser closure filter.

For an allocation h_u=|R_u cap H| (u=2..9), T_a=sum_{u=2}^a h_u
(T_0=T_1=0), cumulative level sets split as
  L_a^L = (L_a cap L) union {0},  |L_a^L| = S[a] - T_a,
  L_a^H = L_a cap H,             |L_a^H| = T_a.
Since kappa <= 1 on L+L, kappa = 0 on L+H, and kappa <= 0 on H+H:
  L_a^L + L_b^L subseteq L_{a+b+1},
  L_a^L + L_b^H subseteq L_{a+b},
  L_a^H + L_b^H subseteq L_{a+b}      (for a+b <= q-1).
For any divisor d|m and a subset sumset A+B subseteq L_r:
  if (m/d) | r*, the order-d subgroup H_d contains r*, so H_d is the
  excluded coset and |A+B| <= m-d; otherwise |A+B| <= |L_r|=S[r].
Kneser gives |A+B| >= d(ceil(|A|/d)+ceil(|B|/d)-1).  If for a pair
(a,b) no divisor d satisfies the appropriate bound, the allocation h
is impossible.  All integer arithmetic.
"""
import itertools


def divisors(m):
    ds = []
    d = 1
    while d * d <= m:
        if m % d == 0:
            ds.append(d)
            if d * d != m:
                ds.append(m // d)
        d += 1
    return sorted(ds)


# pairs (a,b) with a<=b, a,b>=1, target r=a+b <= q-1=8
_PAIRS = [(a, b) for a in range(1, 9) for b in range(a, 8 - a + 1)]


def precompute(m, rho):
    ds = divisors(m)
    rstar = m - 1 - rho
    dinfo = [(d, rstar % (m // d) == 0, m - d) for d in ds]
    return dinfo


def allocation_kdc_ok(S, T, dinfo, m, rho, tuples=None):
    """S[a]=global |L_a| a=0..8; T[a]=H part nonzero levels<=a, T[0]=T[1]=0."""
    # check LH and HH subset sumsets for a<=b, a+b<=8
    for a, b in _PAIRS:
        r = a + b
        sr = S[r]
        # LH: L_a^L (incl 0) + L_b^H; sizes S[a]-T[a], T[b]
        sa = S[a] - T[a]
        sb = T[b]
        if sa > 0 and sb > 0:
            ok = False
            for d, contains_rstar, cap_md in dinfo:
                bound = d * ((sa + d - 1) // d + (sb + d - 1) // d - 1)
                cap = min(sr, cap_md) if contains_rstar else sr
                if bound <= cap:
                    ok = True
                    break
            if not ok:
                return False
        # HH: L_a^H + L_b^H; sizes T[a], T[b]
        sa = T[a]; sb = T[b]
        if sa > 0 and sb > 0:
            ok = False
            for d, contains_rstar, cap_md in dinfo:
                bound = d * ((sa + d - 1) // d + (sb + d - 1) // d - 1)
                cap = min(sr, cap_md) if contains_rstar else sr
                if bound <= cap:
                    ok = True
                    break
            if not ok:
                return False
    return True


def allocation_ok_all(S, n, m, rho, dinfo, caps=None, check_region=True):
    """Check an allocation h2..h8 computed externally via caps."""
    pass


def region_kdc_kill(n, m, rho, caps_split=None, region_bound=False,
                    cap_cache=None):
    """Return True if no allocation h passes region-Kneser (+ optional
    target-region capacity filter)."""
    # S cumulative global sizes
    S = [0] * 9
    S[0] = 1
    cur = 1
    for a in range(1, 9):
        cur += n[a]
        S[a] = cur
    dinfo = precompute(m, rho)
    ranges = [range(n[u] + 1) for u in range(2, 9)]
    n9 = n[9]
    for hs in itertools.product(*ranges):
        s = sum(hs)
        h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        T = [0] * 9
        acc = 0
        for a in range(2, 9):
            acc += hs[a - 2]
            T[a] = acc
        if not allocation_kdc_ok(S, T, dinfo, m, rho):
            continue
        if region_bound:
            import regionbound as rb
            h = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
                 6: hs[4], 7: hs[5], 8: hs[6], 9: h9}
            if not rb.allocation_ok(n, h, caps_split, n9):
                continue
        return False
    return True
