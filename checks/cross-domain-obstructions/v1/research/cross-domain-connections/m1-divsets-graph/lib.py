"""Exact graph / divset utilities for direction 1 (m1, swarm smy159294).

Integer and Fraction arithmetic only in certificate assertions.
The scipy HiGHS call in exact_fractional_matching is used only to find a
candidate basis; the returned primal/dual pair is rationalised and then
verified exactly with Fraction arithmetic.
"""
import itertools
from fractions import Fraction
from collections import deque

import numpy as np
from scipy.optimize import linprog
import networkx as nx


# ---------- monomial divsets ----------
def all_divsets(n, D):
    """All divisor-closed monomial sets in n variables of max degree <= D.
    Monomials are exponent tuples in N^n incl. (0,...,0)."""
    mons = [t for t in itertools.product(range(D + 1), repeat=n) if sum(t) <= D]
    layers = [[t for t in mons if sum(t) == d] for d in range(D + 1)]
    X = {tuple([0] * n)}
    out = []
    def rec(d):
        if d > D:
            out.append(frozenset(X))
            return
        cand = [t for t in layers[d]
                if all(tuple(t[:i] + (t[i] - 1,) + t[i + 1:]) in X
                       for i in range(n) if t[i] > 0)]
        for mask in range(1 << len(cand)):
            add = [cand[i] for i in range(len(cand)) if mask >> i & 1]
            X.update(add)
            rec(d + 1)
            for t in add:
                X.remove(t)
    rec(1)
    return out


def graph_from_divset(X, n):
    """Loopy graph G(X): vertices X*, edges {u,v} (v allowed equal u) with uv in X*."""
    Xset = set(X)
    Xstar = [t for t in Xset if any(t)]
    Xstarset = set(Xstar)
    V = set()
    edges = set()
    loops = set()
    for w in Xstar:
        if sum(w) < 2:
            continue
        for u in itertools.product(*[range(a + 1) for a in w]):
            if not any(u):
                continue
            v = tuple(w[i] - u[i] for i in range(n))
            if not any(v):
                continue
            if u > v:
                continue
            edges.add((u, v))
            V.add(u)
            V.add(v)
            if u == v:
                loops.add(u)
    D = sum(1 for t in Xset if sum(t) >= 2)
    n1 = sum(1 for t in Xset if sum(t) == 1)
    nV1 = sum(1 for v in V if sum(v) == 1)
    return dict(V=V, edges=edges, loops=loops, D=D, n1=n1, nV1=nV1, Xstar=Xstar)


# ---------- exact fractional matching / vertex-cover LP ----------
def exact_fractional_matching(V, edges, loops, weights=None):
    """Exact LP
          max sum_e w_e x_e  s.t.  sum_{e incident v} x_e <= 1, x_e >= 0.
       Edge items: ('e',(u,v)) for true edges, ('l',v) for loops.
       Default weights: 2 for true edge, 1 for loop (vertex coverage number).
       Returns (opt Fraction, primal dict, dual dict); exact primal-dual certificate checked.
    """
    true_edges = [(u, v) for (u, v) in edges if u != v]
    loops = list(set(loops))
    V = list(V)
    idx = {v: i for i, v in enumerate(V)}
    n = len(V)
    items = [('e', e) for e in true_edges] + [('l', v) for v in loops]
    if not items:
        return Fraction(0), {}, {v: Fraction(0) for v in V}
    def objw(item):
        if weights is None:
            return Fraction(2) if item[0] == 'e' else Fraction(1)
        return Fraction(weights[item])
    c = np.array([float(objw(it)) for it in items])
    A = np.zeros((n, len(items)))
    for j, it in enumerate(items):
        if it[0] == 'e':
            u, v = it[1]
            A[idx[u], j] += 1
            A[idx[v], j] += 1
        else:
            A[idx[it[1]], j] += 1
    res = linprog(-c, A_ub=A, b_ub=np.ones(n),
                  bounds=[(0, None)] * len(items), method='highs')
    if not res.success:
        raise RuntimeError(res.message)
    def rat(x):
        return Fraction(x).limit_denominator(10**7)
    x = {it: rat(res.x[j]) for j, it in enumerate(items)}
    y = {V[i]: rat(-res.ineqlin.marginals[i]) for i in range(n)}
    for it in list(x):
        if x[it] < 0 and x[it] > -Fraction(1, 10**9):
            x[it] = Fraction(0)
        if x[it] < 0:
            raise AssertionError(('negative primal', it, x[it]))
    for v in V:
        if y[v] < 0 and y[v] > -Fraction(1, 10**9):
            y[v] = Fraction(0)
        if y[v] < 0:
            raise AssertionError(('negative dual', v, y[v]))
    # exact primal feasibility
    load = {v: Fraction(0) for v in V}
    for it, val in x.items():
        if it[0] == 'e':
            u, v = it[1]
            load[u] += val
            load[v] += val
        else:
            load[it[1]] += val
    for v in V:
        if load[v] > 1:
            raise AssertionError(('load > 1', v, load[v]))
    # exact dual feasibility and strong duality
    primal = sum(objw(it) * x[it] for it in items)
    dual = sum(y.values())
    if primal != dual:
        raise AssertionError(('duality gap', primal, dual))
    for it in items:
        w = objw(it)
        dsum = y[it[1]] if it[0] == 'l' else y[it[1][0]] + y[it[1][1]]
        if dsum < w:
            raise AssertionError(('dual infeasible', it, dsum, w))
    return primal, x, y


def vm_fractional_vertex_cover(V, edges, loops):
    """Fractional vertex-maximal matching number vm_f = max (2*true x + loop x)."""
    opt, _, _ = exact_fractional_matching(list(V), list(edges), list(loops))
    return opt


def vm_integral_from_graph(V, edges, loops):
    """Integral vertex-maximal matching number with loops allowed."""
    V = list(V)
    loopy = set(loops)
    G = nx.Graph()
    G.add_nodes_from(V)
    for u, v in edges:
        if u == v:
            continue
        wt = (0 if u in loopy else 1) + (0 if v in loopy else 1)
        if wt > 0:
            G.add_edge(u, v, weight=wt)
    mw = 0
    if G.number_of_edges():
        M = nx.max_weight_matching(G, maxcardinality=False)
        mw = sum(G[u][v]['weight'] for u, v in M)
    return len(loopy) + mw


# ---------- Tutte-Berge / Gallai-Edmonds ----------
def tutte_berge(H):
    """Exact Tutte-Berge certificate for small simple graph H (brute over U)."""
    M = nx.max_weight_matching(H, maxcardinality=True)
    nu = len(M)
    V = list(H.nodes())
    best_val = -10**9
    best_U = None
    best_odd = None
    if len(V) <= 16:
        for mask in range(1 << len(V)):
            U = {V[i] for i in range(len(V)) if mask >> i & 1}
            rem = [v for v in V if v not in U]
            Hrem = H.subgraph(rem)
            odd = sum(1 for comp in nx.connected_components(Hrem)
                      if len(comp) % 2 == 1)
            val = odd - len(U)
            if val > best_val:
                best_val, best_U, best_odd = val, U, odd
    deficiency = len(V) - 2 * nu
    tb = best_val if best_val != -10**9 else deficiency
    return dict(nu=nu, deficiency=deficiency, tb_value=tb,
                U=best_U, odd=best_odd,
                formula_ok=(tb == deficiency))


def gallai_edmonds(H):
    V = list(H.nodes())
    nu = len(nx.max_weight_matching(H, maxcardinality=True))
    D = set()
    for v in V:
        Hv = H.copy()
        Hv.remove_node(v)
        if len(nx.max_weight_matching(Hv, maxcardinality=True)) == nu:
            D.add(v)
    A = set()
    for v in D:
        for u in H.neighbors(v):
            if u not in D:
                A.add(u)
    C = set(V) - D - A
    comps = [sorted(c) for c in nx.connected_components(H.subgraph(D))]
    return dict(nu=nu, D=sorted(D), A=sorted(A), C=sorted(C), D_components=comps)


# ---------- residue injection test for abstract full divset models ----------
def residue_injection(X, n, m):
    """Return tuple (a_1..a_n) mod m injective on X, or None (exhaustive)."""
    for tup in itertools.product(range(m), repeat=n):
        seen = set()
        ok = True
        for e in X:
            r = sum(tup[i] * e[i] for i in range(n)) % m
            if r in seen:
                ok = False
                break
            seen.add(r)
        if ok:
            return tup
    return None


# ---------- numerical semigroup graph G(S) ----------
def apery_from_gens(gens):
    import heapq
    m = min(gens)
    dist = [None] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return dist


def semigroup_graph_invariants(gens):
    w = apery_from_gens(gens)
    m = min(gens)
    c = max(w) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    X = set(w[1:])
    def delta(a):
        d = (c - a + m - 1) // m
        while a + d * m < c:
            d += 1
        while a + d * m >= c + m:
            d -= 1
        return d
    Dvals = set(a for a in X if any(a - b in X for b in X if b < a))
    e = 1 + len(X) - len(Dvals)
    edges = set()
    V = set()
    loops = set()
    for a in sorted(X):
        for b in sorted(X):
            if b < a:
                continue
            if a + b in X:
                edges.add((a, b))
                V.add(a)
                V.add(b)
                if a == b:
                    loops.add(a)
    vm = vm_integral_from_graph(V, edges, loops)
    L = sum(1 for s in range(c) if s == 0 or (s % m == 0) or s >= w[s % m])
    W = e * L - c
    tau = sum(delta(a) for a in X)
    # Eliahou weights in doubled units mu2: true normal 2q-4, weak 2q-6; loop normal q-2, weak q-3
    weights = {}
    for a, b in edges:
        norm = (delta(a) + delta(b) >= q)
        if a == b:
            weights[('l', a)] = (q - 2) if norm else (q - 3)
        else:
            weights[('e', (a, b))] = (2 * q - 4) if norm else (2 * q - 6)
    mu2f, _, _ = exact_fractional_matching(list(V), list(edges), list(loops), weights=weights)
    # integral weighted matching in doubled units, loops baseline
    loopy = set(loops)
    loopbase = sum(weights[('l', v)] for v in loops)
    G = nx.Graph()
    G.add_nodes_from(V)
    for a, b in edges:
        if a == b:
            continue
        gain = weights[('e', (a, b))]
        if a in loopy:
            gain -= weights[('l', a)]
        if b in loopy:
            gain -= weights[('l', b)]
        if gain > 0:
            G.add_edge(a, b, weight=gain)
    mw = 0
    if G.number_of_edges():
        M = nx.max_weight_matching(G, maxcardinality=False)
        mw = sum(G[a][b]['weight'] for a, b in M)
    mu2i = loopbase + mw
    return dict(m=m, c=c, q=q, rho=rho, e=e, D=len(Dvals), X=X, Dvals=Dvals,
                V=V, edges=edges, loops=loops, vm=vm, tau=tau, L=L, W=W,
                delta=delta, mu2_integral=mu2i, mu2_fractional=mu2f,
                int_tau_bound=Fraction(len(V)) + Fraction(mu2i, 2),
                frac_tau_bound=Fraction(len(V)) + mu2f / 2)
