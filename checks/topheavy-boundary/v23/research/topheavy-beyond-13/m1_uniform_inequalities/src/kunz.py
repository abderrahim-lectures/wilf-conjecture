#!/usr/bin/env python3
"""Self-contained exact Kunz / Apery utilities for member m1 (swarm smy29yzus).

All arithmetic is Python int.  Definitions follow results/topheavy-beyond-11.md
section 1 and results/near-miss-topheavy.md section 1.1.
"""
from math import comb


def gen_kunz(m, qmax):
    """Yield all valid Kunz vectors k=[0,k1,...,k_{m-1}] with 1<=k_i<=qmax."""
    if m == 2:
        for v in range(1, qmax + 1):
            yield (0, v)
        return
    k = [0] * m

    def rec(i):
        if i == m:
            yield tuple(k)
            return
        for v in range(1, qmax + 1):
            k[i] = v
            ok = True
            for a in range(1, i // 2 + 1):
                if k[a] + k[i - a] < v:
                    ok = False
                    break
            if ok:
                for a in range(1, i + 1):
                    s = a + i
                    if s > m and k[a] + v + 1 < k[s - m]:
                        ok = False
                        break
            if ok:
                yield from rec(i + 1)
        k[i] = 0

    yield from rec(1)


def apery_from_kunz(m, k):
    return [i + m * k[i] for i in range(m)]


def in_S(x, X, m):
    if x < 0:
        return False
    return x >= X[x % m]


def compute_primitives(m, X):
    """Minimal generators of S from its Apery set X (exact, O(m^2))."""
    P = [m]
    for rx in range(1, m):
        x = X[rx]
        dec = False
        for r in range(1, m):
            y = X[r]
            if y >= x:
                continue
            z = x - y
            if z >= m and in_S(z, X, m):
                dec = True
                break
        if not dec:
            P.append(x)
    P.sort()
    return P


def invariants_from_apery(m, X):
    """Exact level invariants from an Apery set X[0]=0."""
    if X[0] != 0:
        raise ValueError("X[0] != 0")
    for r in range(m):
        if (X[r] - r) % m != 0:
            raise ValueError("residue mismatch")
    for r in range(m):
        for s in range(m):
            if X[r] + X[s] < X[(r + s) % m]:
                raise ValueError("closure failure")
    c = max(X) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    if q < 2:
        raise ValueError("q<2")
    P = compute_primitives(m, X)
    Pset = set(P)
    e = len(P)
    L = [x for x in range(0, c) if in_S(x, X, m)]
    ell = len(L)
    n = sum(1 for p in P if p < c)

    def lev(x):
        return (x + rho) // m

    alpha = [0] * (q + 1)
    p = [0] * (q + 1)
    alpha[0] = 1
    lm = lev(m)
    if lm <= q - 1:
        p[lm] += 1
    elif lm == q:
        p[q] += 1
    else:
        raise ValueError("m level out of range")
    for r in range(1, m):
        x = X[r]
        l = lev(x)
        if l <= q - 1:
            alpha[l] += 1
            if x in Pset:
                p[l] += 1
        elif l == q:
            if x in Pset:
                p[q] += 1
            else:
                alpha[q] += 1
        else:
            raise ValueError("Apery level out of range")
    if q >= 2:
        assert p[1] == alpha[1] + 1
    assert sum(p[1:q]) == n
    H = sum(alpha[:q])
    dq = H + alpha[q]
    assert H + alpha[q] + p[q] == m
    assert dq == m - p[q]
    ell_alpha = sum((q - i) * alpha[i] for i in range(q))
    assert ell_alpha == ell
    W0 = n * ell - q * dq + rho
    W = e * ell - c
    assert W == W0 + p[q] * (ell - q)
    delta = sum((q - 1 - j) * alpha[j] for j in range(1, q - 1))
    D0 = H - n
    A0 = (q - n) * D0 + q * alpha[q] - n * (n - 1 + delta)
    B0 = (q - 1) * D0 - (n + alpha[q]) * delta
    return dict(m=m, c=c, q=q, rho=rho, P=P, e=e, ell=ell, n=n,
                alpha=alpha, p=p, H=H, dq=dq, W0=W0, W=W, delta=delta,
                D0=D0, A0=A0, B0=B0)


def invariants_from_kunz(m, k):
    return invariants_from_apery(m, apery_from_kunz(m, k))


def apery_from_gens(m, gens):
    """Dijkstra Apery set for exact random controls; None if gcd != 1."""
    import heapq
    from math import gcd
    gs = sorted(set([m] + list(gens)))
    g = 0
    for x in gs:
        g = gcd(g, x)
    if g != 1:
        return None
    INF = 10 ** 30
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for gg in gs:
            nr = (r + gg) % m
            nd = d + gg
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    if any(x >= INF for x in dist):
        return None
    return dist
