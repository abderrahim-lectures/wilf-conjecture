#!/usr/bin/env python3
"""Exact invariants of a numerical semigroup from its minimal generators."""
from math import comb

def semigroup_data(gens):
    gens = sorted(set(gens))
    m = gens[0]
    import heapq
    dist = [None] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if dist[r] != d: continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    ap = list(dist)
    X = sorted(ap)
    c = X[-1] - m + 1
    def inS(x): return x >= ap[x % m]
    P = [g for g in gens if not any(inS(a) and inS(g - a) for a in range(1, g))]
    q = -((-c) // m)
    rho = q * m - c
    n = sum(1 for g in P if g < c)
    alphas = []
    for i in range(q):
        lo = i * m - rho; hi = (i + 1) * m - rho
        alphas.append(sum(1 for x in X if lo <= x < hi))
    Xq = [x for x in X if q * m - rho <= x < (q + 1) * m - rho]
    alpha_q = sum(1 for x in Xq if x not in P)
    dq = sum(alphas) + alpha_q
    absL = sum((q - i) * alphas[i] for i in range(q))
    W0 = n * absL - q * dq + rho
    prof = [sum(1 for g in P if j * m - rho <= g < (j + 1) * m - rho) for j in range(1, q)]
    def decomposable(x):
        for a in range(m, x - m + 1):
            if inS(a) and inS(x - a): return True
        return False
    dj = {}
    for x in X:
        if x == 0: continue
        for i in range(0, q + 2):
            if i * m - rho <= x < (i + 1) * m - rho:
                dj.setdefault(i, [0, 0])[0 if decomposable(x) else 1] += 1
                break
    return dict(m=m, c=c, q=q, rho=rho, P=P, n=n, alphas=alphas, alpha_q=alpha_q,
                dq=dq, absL=absL, W0=W0, prof=prof, dj=dj, X=X, ap=ap)

def test(gens):
    D = semigroup_data(gens)
    q = D['q']; n = D['n']; rho = D['rho']; Lp = sum((j - 1) * D['prof'][j - 1] for j in range(1, q))
    dj = {j: D['dj'][j][0] for j in D['dj']}
    lhs = D['W0'] - rho
    rhs_theirs = n * (n - 1) * (q - 1) - n * Lp + sum((n * (q - j) - q) * dj.get(j, 0) for j in range(2, q + 1))
    rhs_mine = n * n * (q - 1) - q - n * Lp + sum((n * (q - j) - q) * dj.get(j, 0) for j in range(2, q)) - q * dj.get(q, 0)
    print(gens, 'q', q, 'n', n, 'rho', rho, 'W0', D['W0'], 'prof', D['prof'], 'alpha', D['alphas'], 'aq', D['alpha_q'])
    print('   dj', {j: D['dj'][j] for j in D['dj']}, 'X', D['X'], 'P', D['P'])
    print('   lhs', lhs, 'theirs', rhs_theirs, 'mine', rhs_mine, 'theirs-mine', rhs_theirs - rhs_mine)

if __name__ == '__main__':
    for gens in [[5,7],[4,6,7],[5,6,8],[3,7],[6,7,8,9,10],[7,9,11], [8,11,13,14]]:
        test(gens)
