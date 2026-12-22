#!/usr/bin/env python3
r"""Exact invariants of a numerical semigroup S given by generators.

All arithmetic is exact Python integer arithmetic.  No floating point.

Definitions (Eliahou; results/general-profiles.md, results/corrected-q1112.md):
  m       = multiplicity = min(S \ {0})
  c       = conductor = max(N \ S) + 1
  P       = minimal generating set (primitive set), e = |P|
  L       = S cap [0, c),  |L| = c - g
  q       = ceil(c/m),  rho = q*m - c  in [0, m-1]
  I_j     = [j*m - rho, (j+1)*m - rho)   (0 <= j <= q)
  P_j     = P cap I_j, p_j = |P_j| (1 <= j <= q-1)
  X       = Ap(S, m),  X_j = X cap I_j (j <= q-1),  alpha_0 = 1,
  alpha_j = |X_j| (1 <= j <= q-1),  alpha_q = |X_q \ P|
  d_q     = sum_{i=0}^q alpha_i = m - p_q
  b_j     = # decomposable elements of X in I_j  (j <= q-1);
            b_q = alpha_q  (decomposable elements of X in I_q)
  E       = |L| - q = sum_{j=1}^{q-1} (q-j) alpha_j
  D       = m - e - 1 = sum_{j=2}^q b_j      (decomposable nonzero Apery elements)
  W_0     = n|L| - q d_q + rho,   W = e|L| - c = W_0 + p_q(|L| - q)

Master identity (Eliahou):  W_0 = rho + n*E - q*(D+1) = rho + n*E - q*(m - e).
"""
from math import comb, gcd


def membership(gens, c, bound):
    """Boolean list reach[0..bound] with reach[x] = (x in <gens> U [c,inf))."""
    reach = [False] * (bound + 1)
    reach[0] = True
    gs = sorted(set(gens))
    for x in range(bound + 1):
        if x >= c:
            reach[x] = True
            continue
        if reach[x]:
            for g in gs:
                if x + g <= bound:
                    reach[x + g] = True
    return reach


def invariants(gens, c):
    """Exact invariants of S = <gens> U [c, inf)  (gens positive, gcd 1)."""
    gens = sorted(set(gens))
    m = min(gens)
    g = 0
    for x in gens:
        g = gcd(g, x)
    assert g == 1
    bound = c + 3 * m * m + 4 * max(gens) + 10
    reach = membership(gens, c, bound)
    assert reach[c - 1] is False, "conductor smaller than stated"
    P = []
    for x in range(1, c + m):
        if not reach[x]:
            continue
        dec = False
        for a in range(m, x - m + 1):
            if reach[a] and reach[x - a]:
                dec = True
                break
        if not dec:
            P.append(x)
    assert P[0] == m
    e = len(P)
    X = [None] * m
    for x in range(0, c + m):
        r = x % m
        if reach[x] and X[r] is None:
            X[r] = x
    assert all(v is not None for v in X)
    cmax = max(X) - m + 1
    assert cmax == c, (cmax, c)
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho <= m - 1

    def level(x):
        return (x + rho) // m

    pj = [0] * (q + 1)
    for x in P:
        j = level(x)
        assert j <= q
        pj[j] += 1
    Xset = set(X)
    Dj = set()
    for x in X:
        if x == 0:
            continue
        for a in X:
            if a == 0 or a >= x:
                continue
            if (x - a) in Xset:
                Dj.add(x)
                break
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for x in X:
        if x == 0:
            continue
        j = level(x)
        assert j <= q
        if j <= q - 1:
            alpha[j] += 1
    Pset = set(P)
    alpha[q] = sum(1 for x in X if x != 0 and level(x) == q and x not in Pset)
    n = sum(pj[1:q])
    d_q = sum(alpha)
    bj = [0] * (q + 1)
    for x in Dj:
        bj[level(x)] += 1
    Lcount = sum(1 for x in range(c) if reach[x])
    E = Lcount - q
    D = sum(bj[2:q + 1])
    W0 = n * Lcount - q * d_q + rho
    W = e * Lcount - c
    assert Lcount == sum((q - i) * alpha[i] for i in range(q)), (Lcount, alpha)
    assert d_q == m - pj[q], (d_q, m, pj[q])
    Dm = D  # recorded for diagnosis
    assert E == sum((q - j) * alpha[j] for j in range(1, q)), (E, alpha)
    W0check = (rho + n * E - q * (D + 1), rho + n*E - q*(m-e))
    assert W == W0 + pj[q] * (Lcount - q)
    assert W == e * Lcount - c
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    rhs_corr = n * (n * (q - 1) - Lp) - q + sum((n * (q - j) - q) * bj[j] for j in range(2, q + 1))
    pass
    rhs_recorded = n * (n - 1) * (q - 1) - n * Lp + sum((n * (q - j) - q) * bj[j] for j in range(2, q + 1))
    out = dict(m=m, c=c, q=q, rho=rho, e=e, n=n, L=Lcount, P=P, p=pj[1:q], p_q=pj[q],
               alpha=alpha[1:], d_q=d_q, b=bj[1:], E=E, D=D, W0=W0, W=W,
               recorded_gap=(W0 - rho) - rhs_recorded, Lp=Lp)
    out['support12'] = all(x == 0 for x in pj[3:q])
    return out


def Bq(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


if __name__ == '__main__':
    tests = [
        ([14, 36, 37], 98),
        ([14, 22, 23], 56),
        ([26, 66, 69], 182),
        ([98, 250 + 49 + 1, 250 + 49 + 4], 686),
    ]
    for gens, c in tests:
        r = invariants(gens, c)
        print(f"<{gens}> U [{c},inf):")
        for k in ('m', 'c', 'q', 'rho', 'e', 'n', 'L', 'd_q', 'E', 'D', 'W0', 'W',
                  'recorded_gap', 'Lp', 'support12'):
            print(f"    {k} = {r[k]}")
        print('    p =', r['p'], 'p_q =', r['p_q'])
        print('    alpha =', r['alpha'], 'b =', r['b'])
        print('    B_q(n) =', Bq(r['q'], r['n']), 'Phi_q(n) =', Phi(r['q'], r['n']))


def invariants_gens(gens):
    """Exact invariants of S = <gens> (no top fill): computes the conductor itself."""
    gens = sorted(set(gens))
    m = min(gens)
    g = 0
    for x in gens:
        g = gcd(g, x)
    assert g == 1
    # find Apéry set by Dijkstra over residues mod m with edge weights gens
    import heapq
    dist = [None] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if dist[r] is not None and d > dist[r]:
            continue
        for gg in gens:
            nr = (r + gg) % m
            nd = d + gg
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(v is not None for v in dist)
    c = max(dist) - m + 1
    return invariants(gens, c)


def invariants_topfill(m, gens, c, rho_expected=None):
    """Exact invariants of the top-fill semigroup S = <gens> U [c, inf) with
    multiplicity m (so m in <gens> or m = c...); computes Ap(S,m) with top fill."""
    import heapq
    gens = sorted(set(gens))
    assert min(gens) == m or m % min(gens) == 0
    dist = [c + ((r - c) % m) for r in range(m)]
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    X = dist
    assert max(X) == c + m - 1, (max(X), c + m - 1)
    Xs = set(X)
    Xnz = sorted(x for x in X if x != 0)
    # decomposable: x = g + y with g a generator, y in S, x - g >= 0
    def inS(y):
        return y >= 0 and X[y % m] <= y
    D = set()
    for x in Xnz:
        for g in gens:
            if x > g and inS(x - g):
                D.add(x)
                break
    P = [m] + [x for x in Xnz if x not in D]
    P = sorted(set(P))
    e = len(P)
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho <= m - 1

    def lev(x):
        return (x + rho) // m

    pj = [0] * (q + 1)
    for x in P:
        j = lev(x)
        assert j <= q
        pj[j] += 1
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for x in Xnz:
        j = lev(x)
        if j <= q - 1:
            alpha[j] += 1
    alpha[q] = sum(1 for x in Xnz if lev(x) == q and x not in set(P))
    n = sum(pj[1:q])
    d_q = sum(alpha)
    bj = [0] * (q + 1)
    for x in D:
        bj[lev(x)] += 1
    Lcount = sum((c - 1 - x) // m + 1 for x in X if x < c)
    W0 = n * Lcount - q * d_q + rho
    W = e * Lcount - c
    assert Lcount == sum((q - i) * alpha[i] for i in range(q)), (Lcount, alpha)
    assert d_q == m - pj[q], (d_q, m, pj[q])
    assert sum(bj[1:q + 1]) == m - e, (sum(bj), m - e)
    assert W0 == rho + n * (Lcount - q) - q * (m - e)
    assert W == W0 + pj[q] * (Lcount - q)
    return dict(m=m, c=c, q=q, rho=rho, e=e, n=n, L=Lcount, d_q=d_q, W0=W0, W=W,
                p=pj[1:q], p_q=pj[q], alpha=alpha[1:], b=bj[1:], P=P)
