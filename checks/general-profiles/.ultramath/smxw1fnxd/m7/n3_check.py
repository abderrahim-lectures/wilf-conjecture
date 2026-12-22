#!/usr/bin/env python3
"""Check the n=3 q=7 reduced inequality: 7 d0 + 4 d1 + d2 <= 83 + rho - 3 L_p.
d_t = # decomposable Apery elements at level 7-t (t=0,1,2)."""
from math import comb
from fastinv import fast_inv


def dvals(m, rho, q, B):
    """Return (d0,d1,d2) via Apéry combos (decomposable, excluding primitives)."""
    c = q * m - rho
    lim = c + m
    B = sorted(B)
    nb = len(B)
    combo = {}

    def rec(i, val, cnt):
        if i == nb:
            res = val % m
            cur = combo.get(res)
            if cur is None or val < cur:
                combo[res] = val
            return
        b = B[i]
        v = val
        e = 0
        while cnt + e <= q + 1 and v < lim:
            rec(i + 1, v, cnt + e)
            e += 1
            v += b
    rec(0, 0, 0)
    cmod = c % m

    def tail(r):
        return c + ((r - cmod) % m)
    ap = {r: v for r, v in combo.items() if v < tail(r)}
    # primitives: Apéry below c that are not decomposable
    prim = set()
    for r, v in ap.items():
        if v >= c or v == 0:
            continue
        dec = False
        for b in B:
            if b < v:
                rem = v - b
                rr = rem % m
                wv = ap.get(rr, tail(rr))
                if rem >= wv:
                    dec = True
                    break
        if not dec:
            prim.add(v)
    # decomposable Apéry below c+m at levels 5,6,7
    d = {5: 0, 6: 0, 7: 0}
    for r in range(m):
        v = ap.get(r, tail(r))
        if v == 0 or v in prim:
            continue
        j = (v + rho) // m
        if j in d:
            d[j] += 1
    return d[7], d[6], d[5]


def test(m, rho, q, B):
    r = fast_inv(m, rho, q, B)
    if r is None:
        return None
    d0, d1, d2 = dvals(m, rho, q, B)
    n = 3
    Lp = sum((((b + rho) // m) - 1) for b in B)
    lhs = 7 * d0 + 4 * d1 + d2
    rhs = 83 + rho - 3 * Lp
    return lhs <= rhs, lhs, rhs, r


if __name__ == '__main__':
    import random, sys
    # exhaustive n=3: m<=30, all profiles
    worst = None
    cnt = 0
    for m in range(3, 26):
        for rho in range(m):
            for u1 in range(1, 6):
                for u2 in range(u1, 6):
                    for s1 in range(m):
                        b1 = u1 * m - rho + s1
                        if b1 <= m or b1 >= 7 * m - rho:
                            continue
                        for s2 in range(m):
                            b2 = u2 * m - rho + s2
                            if b2 <= b1 or b2 >= 7 * m - rho:
                                continue
                            res = test(m, rho, 7, (b1, b2))
                            if res is None:
                                continue
                            cnt += 1
                            ok, lhs, rhs, r = res
                            if not ok:
                                print(f"VIOLATION m={m} rho={rho} B={(b1,b2)} lhs={lhs} rhs={rhs} {r}")
                                sys.exit(1)
                            if worst is None or rhs - lhs < worst[0]:
                                worst = (rhs - lhs, m, rho, (b1, b2), lhs, rhs, r['slack'])
        print(f"m={m} ok (cnt={cnt})", flush=True)
    print("ALL OK; worst margin:", worst)
