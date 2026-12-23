#!/usr/bin/env python3
"""Exact independent verifier for member m4 (swarm smxz9sn7u, direction d6).

Checks with Python ints only:
1. Binomial identity for the extremal boundary support-{1,2} family:
   for every q=4..200, d_q = C(2q-2,q-1), L = q + sum_{r=1}^{q-1}(q-r-1)C(q+r-2,r),
   q*(L-d_q) == q-d_q, and B_q(q) == q^2-d_q.
2. Explicit small-q instances (q=4,5,6) of the family are actual numerical
   semigroups with the claimed multiplicity, rho, conductor, profile and W0,
   recomputed by exact Dijkstra on Z/mZ and an exact primitive/top check.
3. The exhaustive Kunz-coordinate summaries kunz_q26..q29.txt contain no
   violation of W0>=B_q(n), W0>=0 or W>=0 and are listed in SHA256SUMS.
"""
import heapq, hashlib, os, sys
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))

def Bq(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def check_family_formulas():
    for q in range(4, 201):
        K = 2 * q + 1
        dq = comb(2 * q - 2, q - 1)
        L = q + sum((q - r - 1) * comb(q + r - 2, r) for r in range(1, q))
        assert q * (L - dq) == q - dq, (q, L, dq)
        assert Bq(q, q) == q * q - dq, (q, Bq(q, q), q * q - dq)
        # structural conditions for the explicit construction
        rs = [2 * (K ** i) for i in range(q - 1)]
        m = 2 * (q - 1) * (K ** (q - 2)) + 3
        rho = m - 2
        assert all(2 <= r < m for r in rs)
        assert max(rs) * (q - 1) == m - 3
        assert K > 2 * (q - 1)
        # W0 - rho = q - dq = B_q(q) - q(q-1)
        assert q - dq == Bq(q, q) - q * (q - 1)
        # W0 = rho + q - dq > B_q(q) because m is huge
        assert rho + q - dq > Bq(q, q)
    print('family formulas/identities OK for q=4..200')

def apery_and_profile_family(q):
    """Exact evaluation of the explicit family semigroup instance via Dijkstra."""
    K = 2 * q + 1
    rs = [2 * (K ** i) for i in range(q - 1)]
    m = 2 * (q - 1) * (K ** (q - 2)) + 3
    rho = m - 2
    c = q * m - rho
    # canonical level-2 generators: value m + r_i in I_2 (since r_i >= m-rho = 2)
    gens = [m + r for r in rs]
    # Dijkstra on Z/mZ with arcs gens (value weight)
    INF = 10 ** 100
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    arcs = [(g % m, g) for g in gens]
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist[u]:
            continue
        for r, g in arcs:
            v = u + r
            if v >= m:
                v -= m
            nd = d + g
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    # Apéry = min(dist[r], top(r)); top(r)=c+((r-c)%m)
    alpha = [0] * (q + 1)
    alpha[0] = 1
    p_q = 0
    Lgenus = 0
    maxw = 0
    for r in range(1, m):
        top = c + ((r - c) % m)
        if dist[r] < top:
            x = dist[r]
            is_top = False
        else:
            x = top
            is_top = True
        if x > maxw:
            maxw = x
        Lgenus += (x - r) // m
        lv = (x + rho) // m
        assert 1 <= lv <= q, (q, r, x, lv)
        if is_top:
            if dist[r] > top:
                p_q += 1
            else:
                alpha[q] += 1
        else:
            alpha[lv] += 1
    assert maxw - m + 1 == c
    assert maxw == c + m - 1
    # profile: m in level 1 and every generator m+r_i in level 2
    prof = [0] * (q - 1)
    prof[0] = 1
    for g in gens:
        lv = (g + rho) // m
        assert lv == 2
        prof[1] += 1
    n = sum(prof)
    assert n == q
    dq = m - p_q
    assert sum(alpha) == dq, (q, sum(alpha), dq)
    L = c - Lgenus
    assert L == sum((q - i) * alpha[i] for i in range(q))
    W0 = n * L - q * dq + rho
    assert L == q + sum((q - r - 1) * comb(q + r - 2, r) for r in range(1, q))
    assert dq == comb(2 * q - 2, q - 1)
    assert W0 == rho + q - dq
    assert W0 - rho == Bq(q, q) - q * (q - 1) < Bq(q, q)
    assert W0 > Bq(q, q)
    print(f'explicit witness OK q={q} m={m} rho={rho} prof={tuple(prof)} L={L} dq={dq} W0={W0} W0-rho={W0-rho} B={Bq(q,q)}')

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def check_kunz_summaries():
    manifest = {}
    with open(os.path.join(HERE, 'SHA256SUMS')) as f:
        for line in f:
            h, fn = line.split()
            manifest[fn.lstrip('*')] = h
    for q in (26, 27, 28, 29):
        fn = f'kunz_q{q}.txt'
        path = os.path.join(HERE, fn)
        assert sha256(path) == manifest[fn], ('sha mismatch', fn)
        total = 0
        for line in open(path):
            if line.startswith('m='):
                parts = dict(tok.split('=') for tok in line.split()[1:] if '=' in tok)
                assert int(parts['q']) == q
                assert int(parts['failB']) == 0
                assert int(parts['negW0']) == 0
                assert int(parts['negW']) == 0
                total += int(parts['count'])
        print(f'Kunz summary {fn} OK: {total} semigroups, no failures')
    print('all Kunz summary SHAs and zero-failure fields OK')

if __name__ == '__main__':
    check_family_formulas()
    for q in (4, 5, 6):
        apery_and_profile_family(q)
    check_kunz_summaries()
    print('ALL D6 EXACT CHECKS PASSED')
