#!/usr/bin/env python3
"""Construct the canonical divset model (Eliahou 2024, Prop 2.14) for all
numerical semigroups of genus <= G; verify the divset axioms, the matching
and tameness bounds of Eliahou 2024 / the general-rho bound, exact integers.
"""
import sys
from fractions import Fraction
from genus_tree import enumerate_by_genus
import networkx as nx
from functools import lru_cache

def canonical_divset(S):
    m = S.m
    A = S.A
    dec = sorted(S.A_dec)
    Pstar = sorted(p for p in S.P if p != m)
    idx = {p: i for i, p in enumerate(Pstar)}
    maxA = S.maxA
    # best[v] = (length, tuple of primitive indices sorted) minimal
    best = [None] * (maxA + 1)
    best[0] = ()
    for v in range(1, maxA + 1):
        cand = None
        for p in Pstar:
            if p > v: break
            if best[v - p] is None: continue
            t = tuple(sorted(best[v - p] + (idx[p],)))
            key = (len(t), t)
            if cand is None or key < (len(cand), cand):
                cand = t
        best[v] = cand
    # exponent vectors
    def vec(t):
        v = [0] * len(Pstar)
        for i in t: v[i] += 1
        return tuple(v)
    X = {tuple([0] * len(Pstar))}
    imgs = {}
    for a in dec:
        t = best[a]
        assert t is not None and len(t) >= 2, (S.A, a, t)
        v = vec(t)
        s = sum(Pstar[i] for i in t)
        assert s == a
        X.add(v)
        for i in t:
            u = [0]*len(Pstar); u[i]=1; X.add(tuple(u))
        imgs[v] = a
    # closure check
    for v in list(X):
        for i in range(len(v)):
            if v[i] > 0:
                u = list(v); u[i] -= 1
                assert tuple(u) in X, ("not divisor-closed", S.A, v, i, Pstar)
    # injectivity of f and f(D(X)) = A cap D
    f = {}
    for v in X:
        f[v] = sum(Pstar[i] * v[i] for i in range(len(Pstar)))
    assert len(set(f.values())) == len(X), ("f not injective", S.A)
    usedP = {Pstar[i] for v in X for i in range(len(Pstar)) if v[i] > 0 and sum(v)==1}
    assert set(f.values()) == {0} | set(dec) | usedP, ("f(X) wrong", S.A, set(f.values()), set(dec), usedP)
    # unit vectors may map to primitives in A not in dec: those are in X1 subsets
    # check f(X) subset A
    for v, val in f.items():
        assert val in A, (S.A, v, val)
    # graph G(X)
    Xstar = [v for v in X if any(v)]
    Xset = X
    edges = []
    V = set()
    for i, u in enumerate(Xstar):
        for v in Xstar[i:]:
            w = tuple(u[k] + v[k] for k in range(len(u)))
            if w in Xset and any(w):
                edges.append((u, v))
                V.add(u); V.add(v)
    loops = set(u for (u, v) in edges if u == v)
    # vertex-maximal matching number vm: max #vertices covered
    Vl = sorted(V); nV = len(Vl)
    vi = {v: i for i, v in enumerate(Vl)}
    le = [(u, v) for (u, v) in edges if u != v]
    # DP over bitmask if small, else networkx max weight matching
    if nV <= 18:
        adj = [[] for _ in range(nV)]
        for u, v in le:
            i, j = vi[u], vi[v]
            w = (0 if u in loops else 1) + (0 if v in loops else 1)
            adj[i].append((j, w)); adj[j].append((i, w))
        @lru_cache(None)
        def dp(mask):
            if mask == 0: return 0
            i = (mask & -mask).bit_length() - 1
            bestv = dp(mask & ~(1 << i))
            for j, w in adj[i]:
                if (mask >> j) & 1:
                    val = w + dp(mask & ~(1 << i) & ~(1 << j))
                    if val > bestv: bestv = val
            return bestv
        vm = len(loops) + dp((1 << nV) - 1)
    else:
        G = nx.Graph()
        for v in Vl: G.add_node(v)
        for u, v in le:
            w = (0 if u in loops else 1) + (0 if v in loops else 1)
            if w > 0: G.add_edge(u, v, weight=w)
        M = nx.max_weight_matching(G, maxcardinality=False)
        vm = len(loops) + sum(G[u][v]['weight'] for u, v in M)
    # n = |V ∩ X1|; |X1| = number unit vectors in X
    X1 = [v for v in X if sum(v) == 1]
    nV1 = sum(1 for v in V if sum(v) == 1)
    return dict(X=X, V=V, edges=edges, loops=loops, vm=vm, d=len(dec),
                X1=len(X1), nV1=nV1, Pstar=len(Pstar))

def main(G=14):
    by, total = enumerate_by_genus(G, verbose=False)
    cnt = 0
    bad_tame = 0
    wild_le5 = 0
    tame = 0
    coverW = 0
    coverW0 = 0
    wild_examples = []
    special = 0
    for gg in range(G + 1):
        for S in by[gg]:
            if S.m == 1 or S.q == 0:
                continue
            cnt += 1
            r = canonical_divset(S)
            vm = r['vm']; d = r['d']; n = r['nV1']
            eps = min(S.rho, 1)
            # check Prop 4.1 first inequality delta(A*) >= vm(q-eps)/2
            lhs = Fraction(S.delta_star, 1)
            assert lhs >= Fraction(vm * (S.q - eps), 2), ("delta bound fail", S.A, vm, S.q, S.rho)
            # general-rho W bound
            lb = Fraction((n + 1) * vm * (S.q - eps), 2) - S.q * d + S.rho
            assert Fraction(S.W) >= lb, ("W bound fail", S.A, S.W, lb, vm, d, n, S.q, S.rho, eps)
            if S.W >= 0:
                coverW += 1
            tamecond = (n + 1) * vm >= 2 * d
            if tamecond:
                tame += 1
                if S.rho == 0:
                    # Eliahou Prop 4.5: W0 >= 0
                    assert S.W0 >= 0, ("tame W0<0", S.A)
                    if S.W0 >= 0: coverW0 += 1
            else:
                if vm <= 5:
                    wild_le5 += 1
                    if len(wild_examples) < 10:
                        wild_examples.append((gg, S.A, S.q, S.rho, S.W, S.W0, vm, d, n, r['nV1'], len(r['Pstar']), len(r['X1'])))
            if S.rho == 0:
                special += 1
    print(f"genus<={G}: semigroups tested {cnt} (special {special})")
    print(f"tame canonical divsets: {tame} ; wild canonical divsets: {cnt-tame} (of which vm<=5: {wild_le5})")
    print("wild examples (g,A,q,rho,W,W0,vm,d,n,nV1,rP,rX1):")
    for e in wild_examples:
        print("  ", e)
    print("ALL DIVSET CHECKS PASSED")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 14)
