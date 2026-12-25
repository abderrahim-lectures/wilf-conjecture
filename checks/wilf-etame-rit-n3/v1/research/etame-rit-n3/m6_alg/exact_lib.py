#!/usr/bin/env python3
"""Exact integer utilities for 3-variable monomial downsets (RIT, n=3).

All assertions use Python integers / Fractions only.  The large-graph
matching fallback uses networkx's integer-weight maximum matching, which is
an exact combinatorial algorithm (weights are integers); no floating point
enters any proof assertion.
"""
import itertools
from math import gcd
from fractions import Fraction

try:
    import networkx as nx
except Exception:  # pragma: no cover
    nx = None


# ---------- enumeration of downsets in a fixed-degree simplex ----------
def all_divsets(n, degmax):
    """All divisor-closed X subset N^n with max total degree <= degmax."""
    mons = [t for t in itertools.product(range(degmax + 1), repeat=n)
            if sum(t) <= degmax]
    layers = [[t for t in mons if sum(t) == d] for d in range(degmax + 1)]
    X = {tuple([0] * n)}
    out = []

    def rec(d):
        if d > degmax:
            out.append(frozenset(X))
            return
        cand = [t for t in layers[d]
                if all(tuple(t[:i] + (t[i] - 1,) + t[i + 1:]) in X
                       for i in range(n) if t[i] > 0)]
        for mask in range(1 << len(cand)):
            add = [cand[i] for i in range(len(cand)) if (mask >> i) & 1]
            X.update(add)
            rec(d + 1)
            for t in add:
                X.remove(t)

    rec(1)
    return out


# ---------- intrinsic invariants ----------
def is_downset(X, n=3):
    Xs = set(X)
    if tuple([0] * n) not in Xs:
        return False
    for u in Xs:
        if len(u) != n:
            return False
        for i in range(n):
            if u[i] > 0:
                v = tup_add(u, unit(n, i), -1)
                if v not in Xs:
                    return False
    return True


def unit(n, i):
    v = [0] * n
    v[i] = 1
    return tuple(v)


def tup_add(u, v, coeff=1):
    return tuple(u[i] + coeff * v[i] for i in range(len(u)))


def corners(X, n=3):
    Xs = set(X)
    return [u for u in Xs
            if all(tup_add(u, unit(n, i)) not in Xs for i in range(n))]


def graph_from_divset(X, n=3):
    """Exact loopy graph G(X): vertices endpoints of {u,v}, u,v!=0, u+v in X;
    loops are pairs with u=v."""
    Xs = set(X)
    star = [u for u in Xs if any(u)]
    V = set()
    edges = set()
    loops = set()
    for ii, u in enumerate(star):
        for v in star[ii:]:
            w = tup_add(u, v)
            if w in Xs:
                V.add(u)
                V.add(v)
                if u == v:
                    loops.add(u)
                else:
                    if u > v:
                        u2, v2 = v, u
                    else:
                        u2, v2 = u, v
                    edges.add((u2, v2))
    return dict(V=V, edges=edges, loops=loops)


def vm_dp(V, edges, loops):
    """Exact vertex-maximal matching number by subset DP (small V)."""
    V = list(V)
    idx = {v: i for i, v in enumerate(V)}
    n = len(V)
    loopy = set(loops)
    adj = [[] for _ in range(n)]
    seen = {}
    for u, v in edges:
        if u == v:
            continue
        wt = (0 if u in loopy else 1) + (0 if v in loopy else 1)
        if wt:
            i, j = idx[u], idx[v]
            if i > j:
                i, j = j, i
            if (i, j) not in seen or wt > seen[(i, j)]:
                seen[(i, j)] = wt
    for (i, j), wt in seen.items():
        adj[i].append((j, wt))
        adj[j].append((i, wt))
    memo = {}

    def dp(mask):
        if mask == 0:
            return 0
        if mask in memo:
            return memo[mask]
        i = (mask & -mask).bit_length() - 1
        best = dp(mask & ~(1 << i))
        for j, wt in adj[i]:
            if (mask >> j) & 1:
                val = wt + dp(mask & ~(1 << i) & ~(1 << j))
                if val > best:
                    best = val
        memo[mask] = best
        return best

    return len(loopy) + dp((1 << n) - 1)


def vm_networkx(V, edges, loops):
    if nx is None:
        raise RuntimeError("networkx unavailable for large exact matching")
    V = list(V)
    loopy = set(loops)
    idx = {v: i for i, v in enumerate(V)}
    G = nx.Graph()
    G.add_nodes_from(range(len(V)))
    for u, v in edges:
        if u == v:
            continue
        wt = (0 if u in loopy else 1) + (0 if v in loopy else 1)
        if wt > 0:
            G.add_edge(idx[u], idx[v], weight=wt)
    mw = 0
    if G.number_of_edges():
        M = nx.max_weight_matching(G, maxcardinality=False)
        mw = sum(G[a][b]['weight'] for a, b in M)
    return len(loopy) + mw


def vm_exact(X, n=3):
    gd = graph_from_divset(X, n)
    V = gd['V']
    if len(V) <= 22:
        return vm_dp(V, gd['edges'], gd['loops'])
    return vm_networkx(V, gd['edges'], gd['loops'])


def basic_invariants(X, n=3):
    Xs = set(X)
    m = len(Xs)
    e = sum(1 for u in Xs if sum(u) == 1)
    D = m - 1 - e
    cs = corners(Xs, n)
    gd = graph_from_divset(Xs, n)
    return dict(m=m, e=e, D=D, c=len(cs), corners=sorted(cs), V=gd['V'],
                edges=gd['edges'], loops=gd['loops'], H=hilbert(Xs, n))


def hilbert(X, n=3):
    if not X:
        return ()
    s = max(sum(u) for u in X)
    return tuple(sum(1 for u in X if sum(u) == d) for d in range(s + 1))


def rit_margin(X, n=3, vm=None):
    inv = basic_invariants(X, n)
    if vm is None:
        vm = vm_exact(X, n)
    return (inv['e'] + 1) * vm - 2 * inv['D'], inv, vm


def rit_m_margin(X, modulus, n=3, vm=None):
    inv = basic_invariants(X, n)
    if vm is None:
        vm = vm_exact(X, n)
    return (inv['e'] + 1 + modulus - inv['m']) * vm - 2 * inv['D'], inv, vm


# ---------- exact residue injection mod m ----------
def injection_slope(X, n, m):
    """Return a tuple a in (Z/m)^n with u -> a.u mod m injective on X, else None."""
    if n == 1:
        for a in range(m):
            if len({(u[0] * a) % m for u in X}) == len(X):
                return (a,)
        return None
    if n == 2:
        for a in range(m):
            for b in range(m):
                seen = set()
                ok = True
                for u in X:
                    r = (u[0] * a + u[1] * b) % m
                    if r in seen:
                        ok = False
                        break
                    seen.add(r)
                if ok:
                    return (a, b)
        return None
    if n == 3:
        Xl = list(X)
        if len(Xl) > m:
            return None
        full = (1 << m) - 1
        # masks[d][R] = bitmask of c with (R + d*c) % m == 0
        masks = [[0] * m for _ in range(m)]
        for d in range(m):
            for R in range(m):
                mk = 0
                for c in range(m):
                    if (R + d * c) % m == 0:
                        mk |= 1 << c
                masks[d][R] = mk
        diffs = []
        L = len(Xl)
        for u in range(L):
            for v in range(u + 1, L):
                diffs.append((Xl[u][0] - Xl[v][0],
                              Xl[u][1] - Xl[v][1],
                              Xl[u][2] - Xl[v][2]))
        for a in range(m):
            for b in range(m):
                bad = 0
                possible = True
                for d0, d1, d2 in diffs:
                    R = (d0 * a + d1 * b) % m
                    if d2 % m == 0:
                        if R == 0:
                            possible = False
                            break
                    else:
                        bad |= masks[d2 % m][R]
                        if bad == full:
                            possible = False
                            break
                if possible:
                    # recover one c not in bad and verify directly
                    avail = full & ~bad
                    if avail:
                        c = (avail & -avail).bit_length() - 1
                        vals = [(u[0] * a + u[1] * b + u[2] * c) % m for u in Xl]
                        if len(set(vals)) == len(Xl):
                            return (a, b, c)
        return None
    raise AssertionError('n>3 not needed')


def verify_slope_injective(X, n, m, a):
    vals = [sum(a[i] * u[i] for i in range(n)) % m for u in X]
    return len(set(vals)) == len(X), vals


# ---------- cycle-boundary lemma ----------
def boundary_count(X, alpha):
    """b_alpha = |{u in X : u + alpha not in X}| (u+alpha outside N^n also counts)."""
    Xs = set(X)
    return sum(1 for u in Xs if tuple(u[i] + alpha[i] for i in range(len(u))) not in Xs)


def cycle_boundary_ok(X, m, alpha, slope):
    r = sum(slope[i] * alpha[i] for i in range(len(alpha))) % m
    d = gcd(r, m)
    return d <= boundary_count(X, alpha), d, boundary_count(X, alpha)


# ---------- moment power sums ----------
def power_sum(X, slope, m, k):
    return sum(pow(sum(slope[i] * u[i] for i in range(len(u))), k, m)
               for u in X) % m


def target_power_sum(m, k):
    return sum(pow(r, k, m) for r in range(m)) % m
