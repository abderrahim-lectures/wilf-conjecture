#!/usr/bin/env python3
"""Exact check that the future-multiset table repTab used by search_q4.cpp
never approaches saturation (4e18) on the 571 L=32 width-feasible rows.
Re-derives the table independently in exact Python integers from the row
fields (p1=alpha1, p2, p3; q=4; b1=m+1, b2=2m-rho, b3=3m-rho; B<=maxv)."""
import sys
from math import comb

rows = [tuple(map(int, l.split())) for l in open(sys.argv[1]) if l.strip()]
CAP = 4 * 10**18
max_entry = -1
arg = None
checked = 0
for ri, v in enumerate(rows):
    q = 4
    L, a1, a2, a3, p2, p3, n, D, delta, aq, pq, m, e, rho, z1, z2 = v
    assert q * m - rho == 4 * m - rho
    c = q * m - rho
    maxv = c + m - 1
    # slots per level j=1,2,3: p_1 = alpha_1, p_2, p_3
    slots = {1: a1, 2: p2, 3: p3}
    bmin = {1: m + 1, 2: 2 * m - rho, 3: 3 * m - rho}
    def prod_count(lev, left, B):
        # multiset counts over levels lev..3 with s_lev=left, s_j=slots[j]
        # dynamic program over levels in exact integers
        dp = {0: 1}  # cost -> ways
        cur = {lev: left}
        for j in range(lev, 4):
            s = left if j == lev else slots[j]
            b = bmin[j]
            ndp = {}
            maxc = B // b
            for cost, ways in dp.items():
                for cc in range(0, (B - cost) // b + 1):
                    if cc == 0:
                        w = 1
                    elif s <= 0:
                        w = 0
                    else:
                        w = comb(s + cc - 1, cc)
                    if w == 0: continue
                    nc = cost + cc * b
                    ndp[nc] = ndp.get(nc, 0) + ways * w
            dp = ndp
        # repTab[lev][left][B] = sum over total cost <= B
        return sum(ways for cost, ways in dp.items() if cost <= B)
    # only need max over B: it is the value at B=maxv (all terms nonnegative)
    for lev in (1, 2, 3):
        for left in range(0, slots[lev] + 1):
            val = prod_count(lev, left, maxv)
            checked += 1
            if val > max_entry:
                max_entry = val
                arg = (ri, m, rho, a1, p2, p3, lev, left, maxv)
print(f'REP_BOUND checked={checked} rows={len(rows)} max_entry={max_entry} cap={CAP} arg={arg}')
assert max_entry < CAP, 'repTab saturation threshold reached'
print('REP_BOUND_OK')
