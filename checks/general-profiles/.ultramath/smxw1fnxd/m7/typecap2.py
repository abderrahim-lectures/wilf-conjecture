#!/usr/bin/env python3
"""Type-capacity bound on high-level decomposable Apery elements at depth q."""
from math import comb
from fractions import Fraction


def types_list(nj, q):
    L = q - 1
    res = []

    def rec(u, rem, ms):
        if u == L - 1:
            m = tuple(ms + [rem])
            r = sum(m)
            if r >= 2:
                cap = 1
                for uu in range(L):
                    if m[uu] > 0:
                        cap *= comb(nj[uu] + m[uu] - 1, m[uu])
                U = sum((uu + 1) * m[uu] for uu in range(L))
                if cap > 0:
                    res.append((r, U, cap))
            return
        for x in range(rem + 1):
            if x > 0 and nj[u] == 0:
                continue
            rec(u + 1, rem - x, ms + [x])
    for r in range(2, q + 1):
        rec(0, r, [])
    return res


def dcap(tlist, q, alpha, t):
    j = q - t
    tot = 0
    for (r, U, cap) in tlist:
        if j < r:
            continue
        lo = U - (r - 1) * alpha
        hi = U + r - (r - 1) * alpha
        if lo <= j < hi:
            tot += cap
    return tot


def bound(n, nj, q, alpha, tlist=None):
    nj = tuple(nj) + (0,) * (q - 1 - len(nj))
    if tlist is None:
        tlist = types_list(nj, q)
    Lp = sum((j - 1) * nj[j - 1] for j in range(2, q))
    K = n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n
    E_lb = 0
    for t in range(0, q - 1):
        j = q - t
        if j < 2:
            break
        coef = n * t - q
        if coef < 0:
            E_lb += coef * dcap(tlist, q, alpha, t)
    return K - n * Lp + E_lb


def comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in comps(total - x, parts - 1):
            yield (x,) + rest


if __name__ == '__main__':
    import sys
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    bps = set([Fraction(0), Fraction(1)])
    for r in range(2, q + 1):
        for U in range(r, (q - 1) * r + 1):
            for k in range(0, q + 1):
                a = Fraction(U - k, r - 1)
                if 0 <= a <= 1:
                    bps.add(a)
    bps = sorted(bps)
    samples = set(bps)
    for a, b in zip(bps, bps[1:]):
        samples.add((a + b) / 2)
    samples = sorted(samples)
    print(f"q={q}: {len(samples)} alpha samples")
    for n in range(2, min(q, 8)):
        worst = None
        for nj in comps(n - 1, q - 1):
            tlist = types_list(tuple(nj) + (0,), q)
            for a in samples:
                v = bound(n, nj, q, a, tlist)
                if worst is None or v < worst[0]:
                    worst = (v, nj, a)
        print(f"q={q} n={n}: worst type-cap bound = {worst[0]} at nj={worst[1]} alpha={worst[2]}", flush=True)
