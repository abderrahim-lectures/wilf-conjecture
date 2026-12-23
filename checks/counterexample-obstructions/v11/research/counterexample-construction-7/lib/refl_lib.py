#!/usr/bin/env python3
"""Exact reflection-duality feasibility filter (arithmetic, q=9)."""
from collections import Counter

def pair_feasible_counts(cnt, T, fixed):
    """cnt: dict level->count. Can multiset be partitioned into pairs
    each sum >=T, plus if fixed one unpaired element with 2v>=T?"""
    levels = sorted(cnt)
    total = sum(cnt.values())
    if fixed:
        if total % 2 != 1:
            return False
    else:
        if total % 2 != 0:
            return False
    # choose fixed element if needed
    choices = [None]
    if fixed:
        choices = [v for v in levels if cnt[v] > 0 and 2 * v >= T]
    for fv in choices:
        arr = []
        for v in levels:
            c = cnt[v] - (1 if v == fv else 0)
            if c < 0:
                arr = None; break
            arr.extend([v] * c)
        if arr is None:
            continue
        arr.sort()
        k = len(arr) // 2
        ok = True
        for i in range(k):
            if arr[i] + arr[2 * k - 1 - i] < T:
                ok = False; break
        if ok:
            return True
    return False

def reflection_ok_counts(n, h, m, rho, q=9):
    """n: level counts total (1..q), h: H allocation counts (1..q, h1=0).
    Test reflection duality pairing feasibility on H and on L\\{r*}."""
    rstar = m - 1 - rho
    # H has rho elements, eps=1 => levels >=2, paired by r+r'=m+r* (kappa domain H,H)
    Hcnt = {u: h.get(u, 0) for u in range(1, q + 1)}
    if sum(Hcnt.values()) != rho:
        return False
    if not pair_feasible_counts(Hcnt, q + 1, fixed=(rho % 2 == 1)):
        return False
    # L excluding r*: counts n_u - h_u - [u=q]
    Lcnt = {u: n.get(u, 0) - h.get(u, 0) for u in range(1, q + 1)}
    if Lcnt.get(q, 0) < 1:
        return False
    Lcnt[q] -= 1  # r* itself at level q
    if sum(Lcnt.values()) != rstar - 1:
        return False
    if not pair_feasible_counts(Lcnt, q, fixed=(rstar % 2 == 0)):
        return False
    return True

def reflection_kill_call(n, m, rho, caps=None, aq=None):
    """Return (killed, info). Enumerate all H allocations h2..h8 with
    region allocation_ok (and Pcaps>=aq if aq given), test reflection."""
    raise SystemExit('use probe implementation')
