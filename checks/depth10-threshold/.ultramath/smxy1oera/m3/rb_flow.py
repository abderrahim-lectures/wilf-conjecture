#!/usr/bin/env python3
"""Regional class-flow upper bound RB7 on D for q=4 deficit partitions.

All exact Python integers.  Given a3,a2,a1,m,rho, maximizes over feasible
z2,z1 (numbers of deficit-2 / deficit-1 residues in Z={rstar+1..m-1})
the max-flow value of the transportation network:
  source -> unordered source-class pairs (capacity = #pair occurrences)
  class pair -> target type (w,region) if some sum s=i+j in the region sum
      interval produces deficit w at target region (C=b_i+b_j+eps-b_t)
  target type -> sink (capacity = #positions of that deficit/region).
The max flow is an upper bound on the number of decomposable targets D.
"""
from collections import deque

class Dinic:
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]
    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])
    def flow(self, s, t):
        ans = 0; n = self.n; g = self.g
        while True:
            lv = [-1] * n; lv[s] = 0; dq = deque([s])
            while dq:
                u = dq.popleft()
                for v, c, r in g[u]:
                    if c > 0 and lv[v] < 0:
                        lv[v] = lv[u] + 1; dq.append(v)
            if lv[t] < 0:
                return ans
            it = [0] * n
            def dfs(u, f):
                if u == t: return f
                while it[u] < len(g[u]):
                    e = g[u][it[u]]; v, c, r = e
                    if c > 0 and lv[v] == lv[u] + 1:
                        d = dfs(v, min(f, c))
                        if d:
                            e[1] -= d; g[v][r][1] += d; return d
                    it[u] += 1
                return 0
            while True:
                f = dfs(s, 10**9)
                if not f: break
                ans += f

def flow_bound_for(a3, a2, a1, m, rho, z2, z1):
    rstar = m - 1 - rho
    n = {
        (3, 0): a3, (3, 1): 0,
        (2, 0): a2 - z2, (2, 1): z2,
        (1, 0): a1 - z1, (1, 1): z1,
        (0, 0): rstar - (a3 + (a2 - z2) + (a1 - z1)),
        (0, 1): rho - z2 - z1,
    }
    if any(v < 0 for v in n.values()):
        return -1
    ints = {0: (1, rstar), 1: (rstar + 1, m - 1)}
    classes = [(u, reg, c) for (u, reg), c in n.items() if c > 0 and u > 0]
    L = len(classes)
    edges = []  # (ii,jj,cnt,outcomes)
    for ii in range(L):
        u, ru, cu = classes[ii]
        for jj in range(ii, L):
            v, rv, cv = classes[jj]
            cnt = cu * (cu + 1) // 2 if ii == jj else cu * cv
            if cnt == 0:
                continue
            lo = ints[ru][0] + ints[rv][0]
            hi = ints[ru][1] + ints[rv][1]
            outs = {}
            for s in range(lo, hi + 1):
                if s == m:
                    continue
                eps = 1 if s >= m else 0
                t = s - eps * m
                rt = 0 if t <= rstar else 1
                C = (4 if ru == 0 else 3) + (4 if rv == 0 else 3) + eps - (4 if rt == 0 else 3)
                w = u + v - C
                if 0 <= w <= (4 if rt == 0 else 3) - 1:
                    outs.setdefault((w, rt), set()).add(t)
            if outs:
                edges.append((ii, jj, cnt, {o: len(ts) for o, ts in outs.items()}))
    # node numbering: s=0, class nodes 1..E, outcome nodes, t
    E = len(edges)
    outcomes = [(w, reg) for w in range(4) for reg in (0, 1)]
    oi = {o: 1 + E + i for i, o in enumerate(outcomes)}
    s = 0; t = 1 + E + len(outcomes)
    din = Dinic(t + 1)
    for eidx, (ii, jj, cnt, outs) in enumerate(edges):
        node = 1 + eidx
        din.add(s, node, cnt)
        for o, tcnt in outs.items():
            din.add(node, oi[o], min(cnt, tcnt))
    for o in outcomes:
        din.add(oi[o], t, n.get(o, 0))
    return din.flow(s, t)

def regional_flow_bound(a3, a2, a1, m, rho):
    rstar = m - 1 - rho
    best = 0
    for z2 in range(min(a2, rho) + 1):
        if a2 - z2 > rstar - 1:
            continue
        for z1 in range(min(a1, rho - z2) + 1):
            if a1 - z1 > rstar - 1:
                continue
            v = flow_bound_for(a3, a2, a1, m, rho, z2, z1)
            if v > best:
                best = v
    return best
