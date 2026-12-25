#!/usr/bin/env python3
"""Exact exploration of G(X) for 2-variable downsets X (|X_1|=2).

X is encoded by row widths lam = (lam_0 >= lam_1 >= ... >= lam_{h-1} >= 1),
points (i,j,0) for 0 <= i < h, 0 <= j < lam_i.

G(X): loopy graph on X\{0}, true edge u-v iff u+v in X (u!=v), loop at u iff 2u in X.
vm = maximum number of vertices covered by a matching (loop covers 1, edge covers 2).
Computed exactly via networkx max_weight_matching:
  - true edge weight 2
  - loop represented by private dummy leaf of weight 1
so max weight = number of original vertices covered.
"""
import sys
import networkx as nx


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def points_from_part(lam):
    return [(i, j, 0) for i, w in enumerate(lam) for j in range(w) if (i, j) != (0, 0)]


def build_graph(pts):
    S = set(pts)
    G = nx.Graph()
    G.add_nodes_from(pts)
    for a in range(len(pts)):
        u = pts[a]
        if (2 * u[0], 2 * u[1], 0) in S:
            d = ("d", u)
            G.add_edge(u, d, weight=1)
        for b in range(a + 1, len(pts)):
            v = pts[b]
            if (u[0] + v[0], u[1] + v[1], 0) in S:
                G.add_edge(u, v, weight=2)
    return G


def exact_vm(pts):
    G = build_graph(pts)
    M = nx.algorithms.matching.max_weight_matching(G, maxcardinality=False)
    return sum(G[u][v]["weight"] for (u, v) in M)


def colheights(lam):
    W = lam[0]
    return tuple(sum(1 for w in lam if w > j) for j in range(W))


def is_balanced_dilation(lam):
    if len(lam) % 2 != 0:
        return False
    if any(lam[2 * i] != lam[2 * i + 1] for i in range(len(lam) // 2)):
        return False
    mu = colheights(lam)
    if len(mu) % 2 != 0:
        return False
    if any(mu[2 * i] != mu[2 * i + 1] for i in range(len(mu) // 2)):
        return False
    return True


def half_partition(lam):
    return tuple(lam[2 * i] // 2 for i in range(len(lam) // 2))


def max_corner_box_2d(Y):
    best = 0
    for i, w in enumerate(Y):
        if i + 1 == len(Y) or Y[i + 1] < w:
            box = (i + 1) * w
            if box > best:
                best = box
    return best


if __name__ == "__main__":
    maxn = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    worst = []
    minmargin = 10**9
    count = 0
    bal_count = 0
    bal_minpos = 10**9
    bal_bad = []
    stats = {}
    for n in range(1, maxn + 1):
        nmin = 10**9
        for lam in partitions(n):
            if len(lam) < 2 or lam[0] < 2:
                continue
            pts = points_from_part(lam)
            vm = exact_vm(pts)
            margin = 2 * vm - (n - 3)
            count += 1
            if margin < nmin:
                nmin = margin
            if margin < minmargin:
                minmargin = margin
            if margin < 0:
                worst.append((lam, vm, margin))
            if is_balanced_dilation(lam):
                bal_count += 1
                Y = half_partition(lam)
                my = sum(Y)
                mcb = max_corner_box_2d(Y)
                if margin < bal_minpos:
                    bal_minpos = margin
                if margin < 0:
                    bal_bad.append((lam, vm, margin))
                stats[(my, mcb)] = min(stats.get((my, mcb), 10**9), margin)
        print(f"n={n}: shapes={count} nmin(2vm-(m-3))={nmin}", flush=True)
    print("TOTAL", count, "minmargin", minmargin, "worst", worst[:10])
    print("balanced dilations", bal_count, "minmargin", bal_minpos, "bad", bal_bad[:10])
    print("balanced stats sample:")
    for k in sorted(stats):
        if k[0] <= 16:
            print("  Y-size, maxbox:", k, "minmargin", stats[k])
