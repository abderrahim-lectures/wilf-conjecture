#!/usr/bin/env python3
"""Construct S = <{m} U B> U [c,inf) with c = q*m - rho and verify profile, then
compute exact invariants (including beta table)."""
from math import comb, gcd


def build(m, rho, q, B):
    """B: iterable of generators other than m (assumed in P cap L).
    Returns dict or None if the construction is not a valid semigroup with
    conductor exactly c = q*m - rho and primitive set P cap L = {m} U B."""
    c = q * m - rho
    if c <= 0 or not (0 <= rho < m):
        return None
    gens = sorted(set([m] + list(B)))
    if gens[0] != m:
        return None
    g = 0
    for x in gens:
        g = gcd(g, x)
    if g != 1:
        return None
    # membership below c+m via DP
    lim = c + m
    r = bytearray(lim)
    r[0] = 1
    for x in range(lim):
        if r[x]:
            for gg in gens:
                if x + gg < lim:
                    r[x + gg] = 1
    def inS(x):
        return x >= c or (0 <= x < lim and bool(r[x]))
    # conductor check: c-1 not in S, c in S (c>=c true), and tail is automatic
    if inS(c - 1):
        return None
    # minimal generators below c+m: x in S* with no split
    P = []
    for x in range(1, c + m):
        if not inS(x):
            continue
        dec = False
        for a in range(1, x // 2 + 1):
            if inS(a) and inS(x - a):
                dec = True
                break
        if not dec:
            P.append(x)
    PinL = [p for p in P if p < c]
    if sorted(PinL) != gens:
        return None
    # Apéry set
    w = [None] * m
    for x in range(c + m):
        res = x % m
        if w[res] is None and inS(x):
            w[res] = x
    assert all(v is not None for v in w)
    n = len(PinL)
    pj = [0] * (q + 1)
    for x in PinL:
        j = (x + rho) // m
        if not (1 <= j <= q - 1):
            return None
        pj[j] += 1
    alpha = [0] * (q + 1)
    for x in w:
        j = (x + rho) // m
        if j <= q:
            alpha[j] += 1
    Pset = set(P)
    pq = sum(1 for x in P if c <= x < c + m)
    dq = m - pq
    Lcnt = sum((q - i) * alpha[i] for i in range(q))
    W0 = n * Lcnt - q * dq + rho
    Phi = n * n - comb(n + q - 2, q - 1)
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    # beta table
    Bs = sorted(x for x in PinL if x != m)
    maxx = max(w)
    INF = 10**9
    minlen = [INF] * (maxx + 1)
    minlen[0] = 0
    for s in range(1, maxx + 1):
        best = INF
        for b in Bs:
            if b > s:
                break
            v = minlen[s - b] + 1
            if v < best:
                best = v
        minlen[s] = best
    beta = {}
    for x in w:
        if x == 0 or x == m:
            continue
        j = (x + rho) // m
        if j <= 1:
            continue
        if j == q and x in Pset:
            continue
        l = minlen[x]
        if 2 <= l < INF:
            beta[(j, l)] = beta.get((j, l), 0) + 1
    T = {}
    for (j, rr), v in beta.items():
        T[rr] = T.get(rr, 0) + v
    Delta = W0 - Phi - rho + n * Lp
    return dict(m=m, c=c, q=q, rho=rho, n=n, p=tuple(pj[1:q]), alpha=tuple(alpha[:q]) + (alpha[q] - pq,),
                L=Lcnt, d_q=dq, W0=W0, Phi=Phi, slack=W0 - Phi, Lp=Lp, Delta=Delta,
                beta=beta, T=T, B=tuple(Bs), gens=gens)


def fmt(r):
    return (f"m={r['m']} c={r['c']} q={r['q']} rho={r['rho']} n={r['n']} p={r['p']} "
            f"|L|={r['L']} d_q={r['d_q']} W0={r['W0']} Phi={r['Phi']} slack={r['slack']} "
            f"Lp={r['Lp']} Delta={r['Delta']} T={dict(sorted(r['T'].items()))} "
            f"beta={dict(sorted(r['beta'].items()))}")


if __name__ == '__main__':
    # shifted family q=7, n=3: B={0,1}, D=1, K=6, m=43, rho=m-2K=31, c=6m+2K
    r = build(43, 31, 7, [43 + 6 + 0, 43 + 6 + 1])
    print(fmt(r) if r else None)
    # check n=4: B={0,1,7}, D=7, K>max(5*7,8)=35 -> K=36, m>6*(36+7)=258 -> m=259, rho=m-2K
    r = build(259, 259 - 72, 7, [259 + 36 + b for b in (0, 1, 7)])
    print(fmt(r) if r else None)
