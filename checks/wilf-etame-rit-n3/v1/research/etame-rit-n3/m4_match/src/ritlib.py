#!/usr/bin/env python3
"""Self-contained exact utilities for 3-variable monomial downsets.

All assertions use integers / Fractions only.  Maximum weight matching uses
networkx's exact integer-weight blossom routine; every returned matching is
additionally checked against the definition of G(X).
"""
import itertools
from fractions import Fraction

# ---------- downsets ----------
def all_divsets_3(D):
    """All divisor-closed monomial sets in 3 variables of total degree <= D."""
    mons = [t for t in itertools.product(range(D + 1), repeat=3) if sum(t) <= D]
    layers = [[t for t in mons if sum(t) == d] for d in range(D + 1)]
    X = {(0, 0, 0)}
    out = []
    def rec(d):
        if d > D:
            out.append(frozenset(X)); return
        cand = [t for t in layers[d]
                if all(tuple(t[:i] + (t[i] - 1,) + t[i + 1:]) in X
                       for i in range(3) if t[i] > 0)]
        for mask in range(1 << len(cand)):
            add = [cand[i] for i in range(len(cand)) if mask >> i & 1]
            X.update(add); rec(d + 1)
            for t in add: X.remove(t)
    rec(1)
    return out

def is_divset(X):
    S = set(X)
    if (0, 0, 0) not in S: return False
    for a, b, c in S:
        if a > 0 and (a - 1, b, c) not in S: return False
        if b > 0 and (a, b - 1, c) not in S: return False
        if c > 0 and (a, b, c - 1) not in S: return False
    return True

def n1(X):
    return sum(1 for u in X if u[0] + u[1] + u[2] == 1)

def corners(X):
    S = set(X); out = []
    for u in S:
        if u == (0, 0, 0): continue
        if all((u[0] + (i == 0), u[1] + (i == 1), u[2] + (i == 2)) not in S
               for i in range(3)):
            out.append(u)
    return sorted(out)

def Dcount(X):
    return sum(1 for u in X if u[0] + u[1] + u[2] >= 2)

# ---------- loopy sum graph ----------
def graph_data(X):
    """Directly from the definition: V endpoints, loops, nonloop edges."""
    S = set(X); star = sorted(u for u in S if u != (0, 0, 0))
    V = set(); loops = set(); edges = set()
    for ai, u in enumerate(star):
        for v in star[ai:]:
            w = (u[0] + v[0], u[1] + v[1], u[2] + v[2])
            if w in S:
                V.add(u); V.add(v)
                if u == v: loops.add(u)
                else: edges.add((u, v) if u < v else (v, u))
    return V, loops, edges

def vm_exact(X, verify_cert=True):
    """Exact vertex-maximal matching number (integer weights)."""
    import networkx as nx
    V, loops, edges = graph_data(X)
    G = nx.Graph(); G.add_nodes_from(V)
    for u, v in edges:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt: G.add_edge(u, v, weight=wt)
    mw = 0; M = []
    if G.number_of_edges():
        M = list(nx.max_weight_matching(G, maxcardinality=False))
        mw = sum(G[a][b]['weight'] for a, b in M)
    if verify_cert:
        # direct verification of the matching lower-bound certificate
        used = set()
        for u, v in M:
            assert u != v and u in V and v in V and (u, v) in edges or (v, u) in edges
            assert u not in used and v not in used
            assert (u[0]+v[0], u[1]+v[1], u[2]+v[2]) in set(X)
            used.add(u); used.add(v)
    return len(loops) + mw

def vm_dp(X):
    """Independent exact subset DP for small |V|."""
    V, loops, edges = graph_data(X)
    allv = sorted(V); n = len(allv); idx = {v: i for i, v in enumerate(allv)}
    adj = [[] for _ in range(n)]
    for u, v in edges:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt:
            i, j = idx[u], idx[v]
            adj[i].append((j, wt)); adj[j].append((i, wt))
    memo = {}
    def dp(mask):
        if mask == 0: return 0
        if mask in memo: return memo[mask]
        i = (mask & -mask).bit_length() - 1
        best = dp(mask & ~(1 << i))
        for j, wt in adj[i]:
            if (mask >> j) & 1:
                val = wt + dp(mask & ~(1 << i) & ~(1 << j))
                if val > best: best = val
        memo[mask] = best; return best
    return len(loops) + dp((1 << n) - 1)

# ---------- residue injection (Python controls; bulk C++ does wild D<=4) ----------
def verify_map(X, m, a, b, c):
    seen = set()
    for i, j, k in X:
        r = (i * a + j * b + k * c) % m
        if r in seen: return False
        seen.add(r)
    return True

def has_injection_small(X, m):
    """Exact exhaustive search over (a,b,c) mod m, for small m controls."""
    seen = set()
    for i, j, k in X:
        for a in range(m):
            # simple pruning: evaluate sequentially
            pass
    # direct triple search with early break (small m only)
    pts = list(X)
    for a in range(m):
        for b in range(m):
            for c in range(m):
                s = set(); ok = True
                for i, j, k in pts:
                    r = (i * a + j * b + k * c) % m
                    if r in s: ok = False; break
                    s.add(r)
                if ok: return (a, b, c)
    return None

# ---------- explicit families ----------
def simplex(D):
    return frozenset((i, j, k) for i in range(D + 1) for j in range(D + 1)
                     for k in range(D + 1) if i + j + k <= D)

def box(a, b, c):
    return frozenset((i, j, k) for i in range(a + 1) for j in range(b + 1)
                     for k in range(c + 1))

def book(q):
    """B_q: union of coordinate triangles {(i,0,k):i+k<=q-1}, {(0,j,k):j+k<=q-1}."""
    d = q - 1; X = set()
    for i in range(d + 1):
        for k in range(d + 1 - i):
            X.add((i, 0, k)); X.add((0, i, k))
    return frozenset(X)

def slab(r):
    """S_r = Delta_r^{(2D)} x {0,1} in coordinates (x1,x2,x3)."""
    return frozenset((t, j, k) for t in (0, 1) for j in range(r + 1)
                     for k in range(r + 1) if j + k <= r)

def simplex_formula(D):
    """Closed form for vm(G(Delta_D)), D>=1. Returns (m,Dcount,V,loops,vm)."""
    import math
    m = math.comb(D + 3, 3)
    h = D // 2
    L = math.comb(h + 3, 3) - 1
    if D % 2 == 0:
        vm = 2 * L - math.comb(h + 2, 2)
    else:
        vm = 2 * L
    V = math.comb(D + 2, 3) - 1
    return m, m - 4, V, L, vm

def book_formula(q):
    """Closed form for vm(G(B_q)), q>=2. Returns (m,Dcount,V,loops,t,vm,margin)."""
    V = (q - 1) ** 2 - 1
    t = 2 * q - 1
    m = q * q; D = m - 4
    L = (q // 2) ** 2 - 1 if q % 2 == 0 else ((q - 1) // 2) * ((q - 1) // 2 + 2)
    vm = q * q // 2 - 2 if q % 2 == 0 else (q * q - 3) // 2
    return m, D, V, L, t, vm, 4 * vm - 2 * D

def slab_formula(r):
    """Conjectured/observed closed form for S_r, verified exactly for small r."""
    m = (r + 1) * (r + 2); D = m - 4
    V = r * (r + 2); t = r + 1
    L = (r // 2 + 1) * (r // 2 + 2) // 2 - 1  # T_{floor(r/2)} - 1
    if r % 2 == 0:
        vm = r * r // 2 + 2 * r
    else:
        vm = (r * r + 4 * r - 1) // 2
    return m, D, V, L, t, vm, 4 * vm - 2 * D

def two_box(R):
    """X_R = box(2,R,R) union box(R,2,R), R>=3; exactly two maximal elements."""
    p = (2, R, R); q = (R, 2, R)
    X = box(*p) | box(*q)
    return X
