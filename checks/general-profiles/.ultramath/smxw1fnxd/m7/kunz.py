#!/usr/bin/env python3
"""Kunz-coordinate enumeration and exact invariants at bounded depth."""
from math import comb
from itertools import product


def invariants_kunz(xs, m):
    """xs: tuple of length m-1, xs[i-1] = x_i (Kunz coordinates).
    Returns dict of invariants or None if not a valid semigroup."""
    # validity already assumed by enumerator
    w = [0] + [i + m * xs[i - 1] for i in range(1, m)]
    q = max(xs)
    if q < 1:
        return None
    rstar = max(i for i in range(1, m) if xs[i - 1] == q)
    rho = m - 1 - rstar
    c = q * m - rho
    assert max(w) == c + m - 1
    # membership below c+m
    def inS(x):
        return x >= w[x % m]
    # primitives: m and w_r (r != 0) not decomposable
    prim = []
    for r in range(1, m):
        wr = w[r]
        dec = False
        for i in range(1, m):
            if i == r:
                continue
            wi = w[i]
            if wi < wr and wr - wi >= w[(r - i) % m]:
                dec = True
                break
        if not dec:
            prim.append(wr)
    P = sorted([m] + prim)
    Pset = set(P)
    PinL = [p for p in P if p < c]
    n = len(PinL)
    pj = [0] * (q + 1)
    for x in PinL:
        j = (x + rho) // m
        pj[j] += 1
    alpha = [0] * (q + 1)
    for x in w:
        j = (x + rho) // m
        if j <= q:
            alpha[j] += 1
    # X_q \ P
    alphaq = sum(1 for x in w if (x + rho) // m == q and x not in Pset)
    # |L|
    Lcnt = sum(1 for x in range(c) if inS(x))
    pq = sum(1 for x in P if c <= x < c + m)
    dq = m - pq
    W0 = n * Lcnt - q * dq + rho
    Phi = n * n - comb(n + q - 2, q - 1)
    # beta table via DP minimal length from B
    B = [x for x in PinL if x != m]
    maxx = c + m - 1
    INF = 10**9
    minlen = [INF] * (maxx + 1)
    minlen[0] = 0
    for s in range(1, maxx + 1):
        best = INF
        for b in B:
            if b <= s:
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
    for (j, r), v in beta.items():
        T[r] = T.get(r, 0) + v
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    Delta = W0 - Phi - rho + n * Lp
    return dict(m=m, c=c, q=q, rho=rho, n=n, p=tuple(pj[1:q]), alpha=tuple(alpha[:q]) + (alphaq,),
                L=Lcnt, d_q=dq, W0=W0, Phi=Phi, slack=W0 - Phi, Lp=Lp, Delta=Delta,
                beta=beta, T=T, xs=xs, B=tuple(B))


def valid_kunz(xs, m):
    for i in range(1, m):
        for j in range(i, m):
            if i + j < m:
                if xs[i - 1] + xs[j - 1] < xs[i + j - 1]:
                    return False
            else:
                if xs[i - 1] + xs[j - 1] + 1 < xs[i + j - m - 1]:
                    return False
    return True


def enumerate_kunz(m, Q, q_exact=None):
    """Yield Kunz vectors (as tuples) with max entry <= Q; if q_exact given, max == q_exact."""
    xs = [0] * (m - 1)
    res = []

    def rec(k):
        # assign x_k (1-indexed), k = 1..m-1
        if k == m:
            if q_exact is None or max(xs) == q_exact:
                res.append(tuple(xs))
            return
        LB = 1
        # constraints x_k + x_j + 1 >= x_{k+j-m} for k+j > m, k+j-m < k (assigned)
        for j in range(1, k):
            if k + j > m:
                v = xs[k + j - m - 1] - xs[j - 1] - 1
                if v > LB:
                    LB = v
        UB = Q
        # constraints x_i + x_j >= x_{i+j} for i+j = k < m
        for i in range(1, k):
            j = k - i
            if j >= 1:
                v = xs[i - 1] + xs[j - 1]
                if v < UB:
                    UB = v
        for val in range(LB, UB + 1):
            xs[k - 1] = val
            rec(k + 1)
        xs[k - 1] = 0

    rec(1)
    return res


if __name__ == '__main__':
    import sys, time
    for m in range(2, 9):
        t0 = time.time()
        vecs = enumerate_kunz(m, 30)
        good = [v for v in vecs if valid_kunz(v, m)]
        print(f"m={m}: {len(good)} semigroups ({time.time()-t0:.2f}s)")
