#!/usr/bin/env python3
"""Exact Kunz-coordinate toolkit for W0-rho and profile invariants.

All arithmetic is Python int / Fraction.  Given a numerical semigroup by
its multiplicity m and Kunz vector k[1..m-1] (so the Apery element in
residue r is w_r = r + m*k[r]), together with rho in [0,m-1] and q with
conductor c = q*m - rho, we compute all invariants from the definitions.
"""
from fractions import Fraction as F
from math import comb

def check_kunz(m, k):
    """k is list length m (k[0] unused); verify Kunz inequalities."""
    for i in range(1, m):
        if k[i] < 1:
            return False
    for i in range(1, m):
        for j in range(1, m):
            s = i + j
            if s < m:
                if k[i] + k[j] < k[s]:
                    return False
            else:
                if k[i] + k[j] + 1 < k[s - m]:
                    return False
    return True

def darias(m, rho, q, k):
    """Return dict of invariants computed from definitions + Kunz."""
    # Apery elements
    w = [0] + [r + m * k[r] for r in range(1, m)]
    c = q * m - rho
    # verify conductor c: c-1 not in S (i.e. w[c-1 mod m] > c-1) and max w=c+m-1
    if w[(c - 1) % m] <= c - 1:
        return None
    if max(w) != c + m - 1:
        return None
    # decomposable Apery elements: equality in a Kunz inequality
    # w_i in S+S with w_i = w_a + w_b exactly (a,b in 1..m-1)
    dec = [False] * m
    for i in range(1, m):
        for a in range(1, m):
            b = (i - a) % m
            if b == 0:
                continue
            if w[a] + w[b] == w[i]:
                dec[i] = True
                break
    # primitives
    P = [m] + [w[r] for r in range(1, m) if not dec[r]]
    # levels
    def level(x):
        return (x + rho) // m
    n = 0
    p = [0] * (q + 1)
    for x in P:
        if x < c:
            n += 1
            lv = level(x)
            if 1 <= lv <= q + 1:
                p[lv] += 1
    # profiles only j=1..q-1
    L = [x for x in range(c) if any(False for _ in [])]
    # |L| from Apéry formula: |L| = sum_{i=0}^{q-1}(q-i) alpha_i
    # compute directly by membership using w
    # x in S iff x>=0 and (x - w[x%m])%m==0 and x>=w[x%m]
    def inS(x):
        if x < 0: return False
        return x >= w[x % m]
    Lsz = sum(1 for x in range(c) if inS(x))
    # alpha_j
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for j in range(1, q):
        alpha[j] = sum(1 for r in range(1, m) if level(w[r]) == j)
    # X_q \ P
    alphaq = sum(1 for r in range(1, m) if level(w[r]) == q and dec[r])
    pq = sum(1 for r in range(1, m) if level(w[r]) == q and not dec[r])
    Lp = sum((j - 1) * p[j] for j in range(1, q))
    W0 = n * Lsz - q * (m - pq) + rho
    W = (n + pq) * Lsz - c  # e = |P| < c plus P at level q; P above? e = n + pq?
    return dict(m=m, rho=rho, q=q, c=c, n=n, p=p[1:q], L=Lsz, Lp=Lp,
                pq=pq, W0=W0, W0rho=W0 - rho, W=W,
                alpha=alpha[1:q] + [alphaq], dec=dec, w=w, P=P)

def from_generators(m, gens, q, rho):
    """Build Kunz vector for S=<m,gens> U [c,inf), c=qm-rho, via Dijkstra."""
    import heapq
    c = q * m - rho
    INF = 10**30
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]: continue
        for b in gens:
            nr = (r + b) % m
            nd = d + b
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    # conductor check: c-1 not in S and all >=c in S follows if max Ap = c+m-1
    k = [0] * m
    for r in range(1, m):
        if dist[r] < c:
            w = dist[r]
        else:
            # smallest >= c congruent r mod m
            w = c + ((r - c) % m)
        if w < m + r or (w - r) % m:
            return None
        k[r] = (w - r) // m
    if max(r + m * k[r] for r in range(1, m)) != c + m - 1:
        return None
    if not check_kunz(m, k):
        return None
    return k

if __name__ == '__main__':
    # test known witnesses
    tests = [
        (88, [91, 98], 10, 85),
        (106, [112, 117], 11, 101),
        (126, [133, 138], 12, 119),
        (17, [19], 10, 15),
    ]
    for m, gens, q, rho in tests:
        k = from_generators(m, gens, q, rho)
        print('k?', k is not None, 'm', m)
        if k:
            d = darias(m, rho, q, k)
            print({x: d[x] for x in ['q','n','p','L','Lp','W0','W0rho','W','pq','c']})
