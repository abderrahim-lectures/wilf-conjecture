#!/usr/bin/env python3
"""Exact utilities for 3-variable monomial downsets (plane partitions)."""
from itertools import product

def gen_pp(box):
    """Yield downsets X (frozenset of 3-tuples) in 0<=x<=box[0], etc.
    Generated as plane partitions h[y][z] = max x+1 present, nonincreasing in y,z.
    """
    A, B, C = box
    if A < 0 or B < 0 or C < 0:
        return
    # rows indexed y=0..B, each is nonincreasing tuple of length C+1 entries in 0..A+1
    # Each slice h[y][z] = number of x values 0..A present at (y,z), so 0..A+1.
    def noninc_rows(maxval, length):
        if length == 0:
            yield ()
            return
        # first entry v <= maxval; rest <= v
        for v in range(maxval, -1, -1):
            for rest in noninc_rows(v, length - 1):
                yield (v,) + rest
    cache = {}
    def rows_at(maxval):
        key = (maxval, C+1)
        if key not in cache:
            cache[key] = list(noninc_rows(maxval, C+1))
        return cache[key]
    def rec(y, prev_row, acc):
        if y == B + 1:
            X = []
            for yy, row in enumerate(acc):
                for zz, h in enumerate(row):
                    for xx in range(h):
                        X.append((xx, yy, zz))
            yield frozenset(X)
            return
        # row coordinatewise <= prev_row; since both noninc, need each <=
        for row in rows_at(A+1):
            if prev_row is None or all(row[j] <= prev_row[j] for j in range(C+1)):
                yield from rec(y+1, row, acc + [row])
    yield from rec(0, None, [])
    return

def shape_stats(X):
    m = len(X)
    n1 = sum(1 for u in X if sum(u) == 1)
    D = sum(1 for u in X if sum(u) >= 2)
    maxima = [u for u in X if not any(u[i] < v[i] for i in range(3))
              for v in [None]]  # placeholder replaced below
    return m, n1, D

def maximal_elements(X):
    Xs = X
    return sorted([u for u in Xs if not any(u != v and all(u[i] <= v[i] for i in range(3)) for v in Xs)])

def graph_vm(X):
    """Return (vm, |V|, |L|, |E_distinct|) for G(X) by exact integer networkx matching."""
    import networkx as nx
    Xs = set(X)
    nonzero = [u for u in Xs if u != (0,0,0)]
    V = set()
    loops = set()
    edges = set()
    for ai, u in enumerate(nonzero):
        for v in nonzero[ai:]:
            w = (u[0]+v[0], u[1]+v[1], u[2]+v[2])
            if w in Xs:
                V.add(u); V.add(v)
                if u == v:
                    loops.add(u)
                else:
                    e = (u,v) if u <= v else (v,u)
                    edges.add(e)
    L = len(loops)
    G = nx.Graph()
    # only non-loop edges with positive weight matter, but keep vertices for matching
    for u in V:
        G.add_node(u)
    for u,v in edges:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt > 0:
            G.add_edge(u,v,weight=wt)
    if G.number_of_edges():
        M = nx.algorithms.matching.max_weight_matching(G, maxcardinality=False, weight='weight')
        mw = sum(G[u][v]['weight'] for u,v in M)
    else:
        mw = 0
    return L + mw, len(V), L, len(edges)

def vm_dp(X):
    """Exact subset-DP matching value (no networkx dependence). For modest |V|."""
    Xs = set(X)
    nonzero = [u for u in Xs if u != (0,0,0)]
    Vset = set(); loops = set(); edge_set = set()
    for ai,u in enumerate(nonzero):
        for v in nonzero[ai:]:
            if (u[0]+v[0], u[1]+v[1], u[2]+v[2]) in Xs:
                Vset.add(u); Vset.add(v)
                if u == v: loops.add(u)
                else:
                    e = (u,v) if u <= v else (v,u); edge_set.add(e)
    V = sorted(Vset); idx = {v:i for i,v in enumerate(V)}; n = len(V)
    adj = [[] for _ in range(n)]
    seen = {}
    for u,v in edge_set:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt:
            i,j = idx[u], idx[v]
            if i>j: i,j=j,i
            if (i,j) not in seen or wt>seen[(i,j)]: seen[(i,j)] = wt
    for (i,j),wt in seen.items():
        adj[i].append((j,wt)); adj[j].append((i,wt))
    memo = {0:0}
    def dp(mask):
        if mask in memo: return memo[mask]
        lb = mask & -mask
        i = lb.bit_length()-1
        best = dp(mask ^ lb)
        for j,wt in adj[i]:
            if mask >> j & 1:
                val = wt + dp(mask ^ lb ^ (1<<j))
                if val > best: best = val
        memo[mask] = best
        return best
    return len(loops) + dp((1<<n)-1)

def diffs_of(X):
    Xl = sorted(X)
    out = []
    for i in range(len(Xl)):
        for j in range(i):
            out.append((Xl[i][0]-Xl[j][0], Xl[i][1]-Xl[j][1], Xl[i][2]-Xl[j][2]))
    return out

def injective_triple(X, m):
    """Return a triple (a,b,c) mod m injective on X, or None.
    Exact bitmask over c; assumes 0 in X."""
    if len(X) > m: return None
    Xl = list(X)
    # quick axis/order necessary? no
    full = (1<<m)-1
    masks = [[0]*m for _ in range(m)]
    for d in range(m):
        for R in range(m):
            mk = 0
            for c in range(m):
                if (R + d*c) % m == 0:
                    mk |= 1<<c
            masks[d][R] = mk
    diffs = diffs_of(X)
    # ensure 0 maps 0; then nonzero images must avoid 0. diffs include u-0.
    for a in range(m):
        for b in range(m):
            bad = 0
            ok = True
            for d0,d1,d2 in diffs:
                R = (d0*a + d1*b) % m
                if d2 == 0:
                    if R == 0:
                        ok = False; break
                else:
                    bad |= masks[d2][R]
                    if bad == full:
                        ok = False; break
            if ok:
                # find a c not bad
                avail = full ^ bad
                c = (avail & -avail).bit_length()-1
                return (a % m, b % m, c % m)
    return None

def has_injection(X,m):
    return injective_triple(X,m) is not None

def minimal_injective_modulus(X, start=None, stop=None):
    if start is None: start = len(X)
    if stop is None: stop = start + 2*len(X) + 20
    for m in range(start, stop+1):
        t = injective_triple(X,m)
        if t is not None: return m,t
    return None,None

if __name__ == '__main__':
    for box in [(1,1,1),(2,1,1),(2,2,1),(2,2,2),(3,2,2)]:
        cnt = sum(1 for _ in gen_pp(box))
        print(box, cnt)
