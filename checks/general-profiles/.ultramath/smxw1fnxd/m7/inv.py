#!/usr/bin/env python3
"""Exact invariants of a numerical semigroup given by minimal generators.

Conventions (matching project results/wilf-proof.md, key-lemma-range.md):
  S = <gens> subset N, m = min(gens), Ap(S,m) = {w_0,...,w_{m-1}}.
  c = max(w) - m + 1, q = ceil(c/m), rho = q*m - c.
  I_j = [j*m - rho, (j+1)*m - rho), level(x) = (x + rho)//m.
  L = S cap [0,c), n = |P cap L|, P = minimal generators (includes m).
  p_j = |P cap I_j| for 1<=j<=q-1, alpha_j = |X cap I_j| (j<=q-1),
  alpha_q = |X_q \\ P|, d_q = |D cap I_q| (D = S*+S*).
  B = (P cap L) \ {m}, |B| = n-1.
  beta_{j,r} = # { x in X_j (j<=q-1) or x in X_q \ P (j=q) :
                     x is a sum of exactly r elements of B and not of any s<r }.
  T_r = sum_j beta_{j,r},  h_r^(w) = sum_{j=r}^{min(q,r+w-1)} beta_{j,r}.
  L_p = sum_{j=1}^{q-1} (j-1) p_j.
  W_0 = n|L| - q d_q + rho,
  Phi_q(n) = -C(n,3) - sum_{r=4}^{q-1} C(n+r-2,r) = n^2 - C(n+q-2,q-1).
  Delta = W_0 - Phi_q(n) - rho + n L_p.
All arithmetic is exact Python integers.
"""
from math import comb
from functools import lru_cache


def apery(gens):
    """Ap(S,m) as list indexed by residue: w[r] = least element of S == r (mod m)."""
    m = min(gens)
    INF = 10**18
    # Dijkstra on Z/mZ with edge weights g in gens
    w = [INF] * m
    w[0] = 0
    import heapq
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > w[r]:
            continue
        for g in gens:
            nd = d + g
            nr = nd % m
            if nd < w[nr]:
                w[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return w


def reach_below(gens, bound):
    r = bytearray(bound)
    r[0] = 1
    gs = sorted(set(gens))
    for n in range(bound):
        if r[n]:
            for g in gs:
                if n + g < bound:
                    r[n + g] = 1
    return r


def invariants(gens, full=False):
    gens = tuple(sorted(set(gens)))
    m = gens[0]
    w = apery(gens)
    c = max(w) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    # membership below c+m
    bound = c + m
    rch = reach_below(gens, bound)

    def inS(x):
        return x >= c or (0 <= x < bound and bool(rch[x]))

    # Ap elements, levels
    X = sorted(w)
    P = [m]
    for x in X:
        if x == 0 or x == m:
            continue
        # x in Ap nonzero is primitive iff not x = u + v with u,v in Ap \ {0}
        # equivalently not x - g in S for any generator g < x, x-g>0? Standard:
        # x is a minimal generator iff x - m not in S (as x in Ap)? No:
        # minimal generator iff for all g in gens, g<x: x-g not in S.
        prim = True
        for g in gens:
            if g < x and inS(x - g) and x - g > 0:
                prim = False
                break
        if prim:
            P.append(x)
    P = sorted(P)
    # P cap L
    PinL = [p for p in P if p < c]
    n = len(PinL)
    assert P[0] == m and m in PinL
    # profile
    p = [0] * (q + 1)
    for x in PinL:
        j = (x + rho) // m
        assert 1 <= j <= q - 1
        p[j] += 1
    # alpha
    alpha = [0] * (q + 1)
    for x in X:
        j = (x + rho) // m
        if x == 0:
            assert j == 0
            alpha[0] += 1
        elif j <= q - 1:
            alpha[j] += 1
        elif j == q:
            alpha[q] += 1
    # X_q \ P
    Pset = set(P)
    alpha_q = sum(1 for x in X if (x + rho) // m == q and x not in Pset)
    # |L|
    Lcnt = sum(1 for x in range(c) if inS(x))
    d_q_direct = sum(1 for x in range(c, c + m) if any(inS(a) and inS(x - a) for a in range(1, x // 2 + 1)))
    W0 = n * Lcnt - q * d_q_direct + rho
    # beta table
    B = [x for x in PinL if x != m]
    # exact minimal r length for sums from B: DP over values up to max Ap
    maxx = max(X)
    # len[s] = minimal number of elements of B summing to s (inf if impossible)
    INF = 10**9
    minlen = [INF] * (maxx + 1)
    minlen[0] = 0
    # unbounded knapsack (repetition allowed)
    for s in range(1, maxx + 1):
        best = INF
        for b in B:
            if b <= s and minlen[s - b] + 1 < best:
                best = minlen[s - b] + 1
        minlen[s] = best
    beta = {}
    for x in X:
        if x == 0 or x == m:
            continue
        j = (x + rho) // m
        if j <= 1:
            continue
        if j == q and x in Pset:
            continue
        l = minlen[x]
        if l >= 2 and l < INF:
            beta[(j, l)] = beta.get((j, l), 0) + 1
        elif l < 2:
            # x in X with min length 1 would be in B, impossible for j>=2
            pass
    T = {}
    for (j, r), v in beta.items():
        T[r] = T.get(r, 0) + v
    Phi = -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))
    Phi_alt = n * n - comb(n + q - 2, q - 1)
    assert Phi == Phi_alt, (Phi, Phi_alt)
    Lp = sum((j - 1) * p[j] for j in range(1, q))
    Delta = W0 - Phi - rho + n * Lp
    # verify band identity
    val = n * (n - 1) * (q - 1) + sum(-q * T.get(r, 0) + n * sum(
        sum(beta.get((j, r), 0) for j in range(r, min(q, r + ww - 1) + 1))
        for ww in range(1, q - r + 1)) for r in range(2, q + 1))
    # note: sum over w of h_r^(w) = sum_j (q-j) beta_{j,r}
    val2 = n * (n - 1) * (q - 1) + sum(
        -q * T.get(r, 0) + n * sum((q - j) * beta.get((j, r), 0) for j in range(2, q + 1))
        for r in range(2, q + 1))
    assert val == val2
    assert Delta == val - Phi, (Delta, val - Phi)
    # d_q = n + T
    assert d_q_direct == n + sum(T.values()), (d_q_direct, n, sum(T.values()))
    res = dict(gens=gens, m=m, c=c, q=q, rho=rho, n=n, p=p[1:q], alpha=alpha[:q] + [alpha_q],
               alpha_full=alpha, L=Lcnt, d_q=d_q_direct, W0=W0, Phi=Phi, slack=W0 - Phi,
               Lp=Lp, Delta=Delta, beta=beta, T=T, B=B, PinL=PinL)
    if full:
        res['ap'] = X
    return res


def fmt(r):
    return (f"m={r['m']} c={r['c']} q={r['q']} rho={r['rho']} n={r['n']} "
            f"p={tuple(r['p'])} alpha={tuple(r['alpha'])} |L|={r['L']} d_q={r['d_q']} "
            f"W0={r['W0']} Phi={r['Phi']} slack={r['slack']} Lp={r['Lp']} Delta={r['Delta']} "
            f"T={dict(sorted(r['T'].items()))}")


if __name__ == '__main__':
    import sys
    tests = [
        (5, 7),
        (14, 22, 23),
        (19, 26, 27),
        (4677, 5681, 5682, 5737, 5747),
    ]
    for gs in tests:
        r = invariants(list(gs))
        print(fmt(r))
