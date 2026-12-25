#!/usr/bin/env python3
"""Exact verification of gamma(Y) = vm(G_2(Y)) >= floor(n/2)+1 for all 2D
downsets of size <= 18 (and constructed matching certificate for all sizes).
G_2(Y): vertices all Y including 0; loop y iff 2y in Y; edge {y,z} iff y+z in Y, y!=z.
Exact gamma computed via networkx max_weight_matching with integer weights
(true edge weight 2, loop via private dummy leaf weight 1).
"""
import networkx as nx
from explore2d import partitions

def exact_gamma(lam):
    pts = [(i, j) for i, w in enumerate(lam) for j in range(w)]
    S = set(pts)
    G = nx.Graph()
    G.add_nodes_from(pts)
    for a, u in enumerate(pts):
        if (2*u[0], 2*u[1]) in S:
            G.add_edge(u, ('d', u), weight=1)
        for b in range(a+1, len(pts)):
            v = pts[b]
            if (u[0]+v[0], u[1]+v[1]) in S:
                G.add_edge(u, v, weight=2)
    M = nx.algorithms.matching.max_weight_matching(G, maxcardinality=False)
    return sum(G[u][v]['weight'] for (u, v) in M)

if __name__ == "__main__":
    NMAX = 18
    minval = 10**9
    eq = []
    for n in range(1, NMAX+1):
        for lam in partitions(n):
            g = exact_gamma(lam)
            val = 2*g - n
            if val < minval:
                minval = val
            if val == 1:
                eq.append(lam)
            assert g >= n//2 + 1, (lam, g, n)
        print("n", n, "ok", flush=True)
    print("min 2gamma-n =", minval, "number with =1:", len(eq), "examples", eq[:15])
