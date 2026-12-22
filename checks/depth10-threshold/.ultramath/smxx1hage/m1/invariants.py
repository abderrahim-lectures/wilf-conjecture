"""Exact invariants and top-strip surgery for numerical semigroups.

All arithmetic is Python int / Fraction; no floating point.
Semigroups are represented by a finite generator list `gens` (positive ints)
plus the convention that the generated semigroup is closed up to and beyond
its conductor; we always compute the Apéry set explicitly and derive c.
"""
from fractions import Fraction
from math import gcd
import heapq


def apery_from_gens(gens):
    gens = sorted(set(int(g) for g in gens if g > 0))
    m = gens[0]
    # Dijkstra on Z/mZ
    INF = None
    dist = [None] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if dist[r] != d:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return m, dist


def semigroup_data(gens):
    """Compute all invariants from a generator list (the generated semigroup)."""
    gens = sorted(set(int(g) for g in gens if g > 0))
    m, X = apery_from_gens(gens)
    assert all(x is not None for x in X)
    maxX = max(X)
    c = maxX - m + 1  # conductor
    q = (c + m - 1) // m
    rho = q * m - c
    # levels of Apéry elements
    lev = [(w + rho) // m for w in X]  # lev[0]=0
    # primitive generators: w_r in X\{0} not sum of two nonzero Apéry elements
    Xset = set(X)
    prim_res = []
    for r in range(1, m):
        w = X[r]
        decomposable = False
        for a in range(1, m):
            wa = X[a]
            if wa >= w:
                continue
            b = (r - a) % m
            if b == 0:
                continue
            if wa + X[b] == w:
                decomposable = True
                break
        if not decomposable:
            prim_res.append(r)
    P = [m] + [X[r] for r in prim_res]
    # profiles and levels
    p = [0] * (q + 1)  # p[1..q]
    alpha = [0] * (q + 1)
    for r in range(m):
        j = lev[r]
        if j <= q - 1:
            alpha[j] += 1
        # else j == q
    # alpha_q = |X_q \ P|
    alpha_q = sum(1 for r in range(m) if lev[r] == q and r not in set(prim_res))
    alpha[q] = alpha_q
    # p_j counts over all primitive generators including m
    for w in P:
        j = (w + rho) // m
        assert 1 <= j <= q, (w, j, q)
        p[j] += 1
    n = sum(p[1:q])
    assert n == sum(1 for w in P if w < c)
    dq = sum(alpha[0:q]) + alpha_q
    if q >= 2:
        assert dq == m - p[q], (dq, m, p[q])
    Lcnt = sum((q - i) * alpha[i] for i in range(q))
    # direct |L|
    Ldirect = sum(1 for x in range(c) if x >= X[x % m])
    assert Lcnt == Ldirect, (Lcnt, Ldirect)
    e = len(P)
    W0 = n * Lcnt - q * dq + rho
    W = e * Lcnt - c
    return {
        'gens': gens, 'm': m, 'X': X, 'c': c, 'q': q, 'rho': rho,
        'lev': lev, 'P': P, 'prim_res': prim_res, 'p': p,
        'alpha': alpha[:q] + [alpha_q], 'n': n, 'dq': dq,
        'L': Lcnt, 'e': e, 'W0': W0, 'W': W, 'p_q': p[q],
    }


def top_strip_gaps(d):
    c, m, X = d['c'], d['m'], d['X']
    return [x for x in range(c - m, c) if x < X[x % m]]


def add_top_gap(d, x):
    """S' = S union {x} for x a gap in I_{q-1} with x < c-1."""
    assert x in top_strip_gaps(d) and x < d['c'] - 1
    return semigroup_data(d['gens'] + [x])


def top_primitives(d):
    return [w for w in d['P'] if d['c'] - d['m'] <= w < d['c']]


def remove_top_primitive(d, x):
    r"""S^- = S \ {x} for x in P cap I_{q-1} (semigroup with same tail)."""
    assert x in top_primitives(d)
    r = x % d['m']
    assert d['X'][r] == x
    Xp = list(d['X'])
    Xp[r] = x + d['m']
    return semigroup_from_apery(Xp)


def semigroup_from_apery(X):
    """Build all invariants from an Apéry set X (list indexed by residue)."""
    m = len(X)
    assert X[0] == 0 and all(X[r] % m == r % m for r in range(m))
    assert len(set(X)) == m
    maxX = max(X)
    c = maxX - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    lev = [(w + rho) // m for w in X]
    prim_res = []
    for r in range(1, m):
        w = X[r]
        dec = False
        for a in range(1, m):
            wa = X[a]
            if wa >= w:
                continue
            b = (r - a) % m
            if b == 0:
                continue
            if wa + X[b] == w:
                dec = True
                break
        if not dec:
            prim_res.append(r)
    P = [m] + [X[r] for r in prim_res]
    p = [0] * (q + 1)
    alpha = [0] * (q + 1)
    for r in range(m):
        j = lev[r]
        if j <= q - 1:
            alpha[j] += 1
    alpha_q = sum(1 for r in range(m) if lev[r] == q and r not in set(prim_res))
    alpha[q] = alpha_q
    for w in P:
        j = (w + rho) // m
        if j <= q:
            p[j] += 1
    n = sum(p[1:q]) if q >= 1 else 0
    dq = sum(alpha[0:q]) + alpha_q
    Lcnt = sum((q - i) * alpha[i] for i in range(q))
    e = len(P)
    W0 = n * Lcnt - q * dq + rho
    W = e * Lcnt - c
    # generators: minimal generators can be reconstructed from Apéry + tail c
    gens = P + [t for t in range(c, c + m) if t not in P]
    return {
        'gens': gens, 'm': m, 'X': list(X), 'c': c, 'q': q, 'rho': rho,
        'lev': lev, 'P': P, 'prim_res': prim_res, 'p': p,
        'alpha': alpha, 'n': n, 'dq': dq,
        'L': Lcnt, 'e': e, 'W0': W0, 'W': W, 'p_q': p[q] if q >= 1 else 0,
    }


def kunz_apery(m, x):
    """x = (x_1,...,x_{m-1}); returns X or None if Kunz fails."""
    X = [0] + [r + m * x[r - 1] for r in range(1, m)]
    for i in range(1, m):
        for j in range(i, m):
            s = i + j
            if s < m:
                if x[i - 1] + x[j - 1] < x[s - 1]:
                    return None
            elif s > m:
                if x[i - 1] + x[j - 1] + 1 < x[s - m - 1]:
                    return None
    return X


def remove_primitive(d, x):
    r"""S^- = S \ {x} for any primitive x in P cap L, x != m."""
    assert x in d['P'] and x != d['m'] and x < d['c']
    r = x % d['m']
    assert d['X'][r] == x
    Xp = list(d['X'])
    Xp[r] = x + d['m']
    return semigroup_from_apery(Xp)


if __name__ == '__main__':
    # quick smoke test: q=7 witness
    S = semigroup_data([14, 36, 37, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111])
    print({k: S[k] for k in ('m','c','q','rho','n','L','dq','e','W0','W','p','alpha')})
