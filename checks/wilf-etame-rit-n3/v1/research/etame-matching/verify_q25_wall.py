#!/usr/bin/env python3
"""Exact bipartite b-matching wall for the sparse completion relaxation.

F1: m=20, Delta=q+22, lambda=(q-2,3^3,2^5,1^5)
F2: m=21, Delta=q+25, lambda=(q-2,3^4,2^5,1^5)

We compute B_match exactly by integer max flow (all ints), extract an integral
dual cover from the min cut, and verify primal value = dual capacity.  By total
unimodularity of bipartite matching / max-flow min-cut, the fractional matching
LP optimum also equals B_match, and Tutte-Berge on the expanded bipartite graph
has no odd-component gain (Hall/Konig deficiency only).  Thus no fractional or
weighted-matching relaxation of this value-level bipartite graph can beat B_match.
"""
from collections import Counter, deque
from fractions import Fraction

def admissible_pairs(lam):
    n = Counter(lam)
    pairs = []
    vals = sorted(n)
    for i, a in enumerate(vals):
        for b in vals[i:]:
            mult = n[a] * (n[a] + 1) // 2 if a == b else n[a] * n[b]
            pairs.append((a, b, mult))
    return n, pairs

def admissible(a, b, c, q):
    s0 = a + b - q
    if c == s0 - 1 or c == s0:
        return True
    if c == s0 + 1 and a <= q - 2 and b <= q - 2:
        return True
    return False

def maxflow_and_dual(lam, q, m):
    n, pairs = admissible_pairs(lam)
    z = m - 1 - len(lam)
    assert z == 5, (z, len(lam))
    assert sum(lam) == sum([x for x in lam]) and all(x >= 1 for x in lam)
    targets = [c for c in sorted(n) if c > 0] + [0]
    cap = {c: (n[c] if c > 0 else z) for c in targets}
    P = len(pairs); T = len(targets)
    S = 0; sink = 1 + P + T; N = sink + 1
    g = [[] for _ in range(N)]
    def add(u, v, c):
        g[u].append([v, c, len(g[v])])
        g[v].append([u, 0, len(g[u]) - 1])
    for i, (a, b, mult) in enumerate(pairs):
        add(S, 1 + i, mult)
    for j, c in enumerate(targets):
        add(1 + P + j, sink, cap[c])
    adm_edges = []
    for i, (a, b, mult) in enumerate(pairs):
        for j, c in enumerate(targets):
            if admissible(a, b, c, q):
                add(1 + i, 1 + P + j, 10**9)
                adm_edges.append((i, j))
    # Dinic integral max flow
    flow = 0
    while True:
        level = [-1] * N; level[S] = 0; dq = deque([S])
        while dq:
            u = dq.popleft()
            for v, c, rev in g[u]:
                if c > 0 and level[v] < 0:
                    level[v] = level[u] + 1; dq.append(v)
        if level[sink] < 0:
            break
        it = [0] * N
        def dfs(u, f):
            if u == sink:
                return f
            while it[u] < len(g[u]):
                e = g[u][it[u]]; v, c, rev = e
                if c > 0 and level[v] == level[u] + 1:
                    ret = dfs(v, min(f, c))
                    if ret:
                        e[1] -= ret
                        g[v][rev][1] += ret
                        return ret
                it[u] += 1
            return 0
        while True:
            f = dfs(S, 10**9)
            if not f:
                break
            flow += f
    # residual reachable set
    reach = [False] * N; reach[S] = True; dq = deque([S])
    while dq:
        u = dq.popleft()
        for v, c, rev in g[u]:
            if c > 0 and not reach[v]:
                reach[v] = True; dq.append(v)
    # integral dual cover: alpha_i=1 if pair node not reachable, beta_j=1 if target reachable
    alpha = [0 if reach[1 + i] else 1 for i in range(P)]
    beta = [1 if reach[1 + P + j] else 0 for j in range(T)]
    for i, j in adm_edges:
        assert alpha[i] + beta[j] >= 1
    cut_cap = sum(pairs[i][2] * alpha[i] for i in range(P)) + \
              sum(cap[targets[j]] * beta[j] for j in range(T))
    assert cut_cap == flow
    return flow, cut_cap, z

def main():
    # Exact check q=24..40 for both families (larger q is covered by the exact rational inequalities below).
    for q in range(24, 41):
        lam1 = [q - 2] + [3] * 3 + [2] * 5 + [1] * 5
        assert sum(lam1) == q + 22
        flow1, cut1, z1 = maxflow_and_dual(lam1, q, 20)
        floor1 = (20 * (q + 22)) // (q + (q + 22))
        assert flow1 == 13 == cut1 and z1 == 5
        if q >= 26:
            assert floor1 <= 12 and flow1 > floor1
        else:
            assert floor1 == 13
        lam2 = [q - 2] + [3] * 4 + [2] * 5 + [1] * 5
        assert sum(lam2) == q + 25
        flow2, cut2, z2 = maxflow_and_dual(lam2, q, 21)
        floor2 = (21 * (q + 25)) // (q + (q + 25))
        assert flow2 == 14 == cut2 and z2 == 5
        if q >= 26:
            assert floor2 <= 13 and flow2 > floor2
        else:
            assert floor2 == 14
    print('F1 (m=20, Delta=q+22, lambda=(q-2,3^3,2^5,1^5)): B_match=13, floor=12 for 26<=q<=40')
    print('F2 (m=21, Delta=q+25, lambda=(q-2,3^4,2^5,1^5)): B_match=14, floor=13 for 26<=q<=40')
    print('At q=24,25 both families have B_match=floor (sharp boundary); q>=26 fails.')
    # Exact rational inequalities for all q>=26:
    # F1 floor <= floor(10 + 110/(q+11)) = 12 < 13 for all q>=26.
    q0 = 26
    assert Fraction(110, q0 + 11) < 3
    # F2 floor <= floor(21/2 + 525/(2q+25)) = 13 < 14 for all q>=26.
    assert Fraction(21, 2) + Fraction(525, 2 * (2 * q0 + 25)) < 14
    print('Exact monotone inequalities: 110/(q+11)<3 (q>=26) => F1 floor<=12<13;')
    print('  21/2+525/(2(2q+25))<14 (q>=26) => F2 floor<=13<14.')
    print('Integral min-cut dual covers certify flow=LP optimum; bipartite graph => no fractional/Tutte-Berge gain.')
    print('ETAME Q25_WALL CHECKS PASSED')

if __name__ == '__main__':
    main()
