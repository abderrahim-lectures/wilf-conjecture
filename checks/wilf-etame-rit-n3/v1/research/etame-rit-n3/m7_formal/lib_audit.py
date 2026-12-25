#!/usr/bin/env python3
"""Independent exact auditor for 3-variable monomial downsets.

Standard-library only, integer arithmetic only in all assertions.
Definitions follow the task statement verbatim.

All files in this directory are self-contained; this module does not import
any repository research code.
"""
from itertools import product
from math import gcd

# ---------- downsets ----------
def is_divisor_closed(X, n=3):
    X = set(X)
    if tuple([0]*n) not in X:
        return False
    for u in X:
        if len(u) != n or any(x < 0 for x in u):
            return False
        for i in range(n):
            if u[i] > 0:
                v = u[:i] + (u[i]-1,) + u[i+1:]
                if v not in X:
                    return False
    return True

def all_divsets(n, D):
    """All divisor-closed monomial sets in n variables of max degree <= D."""
    mons = [t for t in product(range(D+1), repeat=n) if sum(t) <= D]
    layers = [[t for t in mons if sum(t) == d] for d in range(D+1)]
    X = {tuple([0]*n)}
    out = []
    def rec(d):
        if d > D:
            out.append(frozenset(X)); return
        cand = [t for t in layers[d]
                if all(t[:i]+(t[i]-1,)+t[i+1:] in X
                       for i in range(n) if t[i] > 0)]
        for mask in range(1 << len(cand)):
            add = [cand[i] for i in range(len(cand)) if (mask >> i) & 1]
            X.update(add); rec(d+1)
            for t in add: X.remove(t)
    rec(1)
    return out

def all_downsets_box(A,B,C, max_size=None):
    """All divisor-closed subsets of [0,A]x[0,B]x[0,C], optional size cap.
    Recursive over monomials in a linear extension (by total degree, then coords)."""
    coords = list(product(range(A+1), range(B+1), range(C+1)))
    coords.sort(key=lambda t: (sum(t), t))
    coords = [t for t in coords if t != (0,0,0)]
    # precompute predecessors
    preds = {}
    for t in coords:
        ps = []
        for i in range(3):
            if t[i] > 0:
                ps.append(t[:i]+(t[i]-1,)+t[i+1:])
        preds[t] = ps
    X = {(0,0,0)}
    out = []
    def rec(pos):
        if pos == len(coords):
            out.append(frozenset(X)); return
        t = coords[pos]
        # skip t
        rec(pos+1)
        # include t if all predecessors present and size cap
        if (max_size is None or len(X) < max_size) and all(p in X for p in preds[t]):
            X.add(t); rec(pos+1); X.remove(t)
    rec(0)
    return out

# ---------- loopy graph and exact vm ----------
def graph_from_divset(X):
    X = set(X)
    Xs = [u for u in X if any(u)]
    V = set(); edges = set(); loops = set()
    for i,u in enumerate(Xs):
        for v in Xs[i:]:
            w = tuple(u[k]+v[k] for k in range(3))
            if w in X:
                V.add(u); V.add(v)
                if u == v:
                    loops.add(u)
                edges.add((u,v) if u <= v else (v,u))
    return V, edges, loops

def vm_exact(X, return_matching=False):
    """Exact vertex-maximal matching number for small |V| by subset DP.

    Formula: |L| + max weight matching on non-loop edges, weight(u,v)=
    [u notin L]+[v notin L].
    """
    V, edges, loops = graph_from_divset(X)
    Vl = sorted(V)
    idx = {v:i for i,v in enumerate(Vl)}
    n = len(Vl)
    loopy = set(loops)
    if n > 24:
        raise ValueError(f'vm_exact DP too large: {n} vertices')
    adj = [[] for _ in range(n)]
    seen = {}
    for u,v in edges:
        if u == v: continue
        wt = (0 if u in loopy else 1) + (0 if v in loopy else 1)
        if wt == 0: continue
        i,j = sorted((idx[u], idx[v]))
        if (i,j) not in seen or wt > seen[(i,j)]:
            seen[(i,j)] = wt
    for (i,j),wt in seen.items():
        adj[i].append((j,wt)); adj[j].append((i,wt))
    from functools import lru_cache
    @lru_cache(None)
    def dp(mask):
        if mask == 0: return 0
        i = (mask & -mask).bit_length()-1
        best = dp(mask & ~(1<<i))
        for j,wt in adj[i]:
            if (mask >> j) & 1:
                val = wt + dp(mask & ~(1<<i) & ~(1<<j))
                if val > best: best = val
        return best
    val = len(loopy) + dp((1<<n)-1)
    if return_matching:
        return val, dict(V=len(Vl), loops=len(loopy), edges=len(edges))
    return val

def invariants(X):
    X = set(X)
    n1 = sum(1 for u in X if sum(u) == 1)
    D = sum(1 for u in X if sum(u) >= 2)
    V, edges, loops = graph_from_divset(X)
    return dict(size=len(X), n1=n1, D=D, nV=len(V), nE=len(edges), nL=len(loops))

# ---------- exact residue injection existence ----------
_MASK3_CACHE = {}
def _get_masks3(m):
    if m in _MASK3_CACHE:
        return _MASK3_CACHE[m]
    masks = [[0]*m for _ in range(m)]
    for d in range(m):
        for R in range(m):
            mk = 0
            for c in range(m):
                if (R + d*c) % m == 0:
                    mk |= 1 << c
            masks[d][R] = mk
    _MASK3_CACHE[m] = masks
    return masks

def injection_witness(X, m, n=3, stop_first=True):
    """Return (a1,..,an) with a.u mod m injective on X, or None.

    Exhaustive but pruned using difference vectors and bitmasks.
    Exact, standard-library only.  For n<=3.
    """
    Xl = sorted(set(X))
    if len(Xl) > m:
        return None
    if n == 1:
        for a in range(m):
            if len({(u[0]*a) % m for u in Xl}) == len(Xl):
                return (a,)
        return None
    if n == 2:
        diffs = []
        for i in range(len(Xl)):
            for j in range(i):
                d = (Xl[i][0]-Xl[j][0], Xl[i][1]-Xl[j][1])
                if d != (0,0): diffs.append(d)
        for a in range(m):
            for b in range(m):
                if all((d[0]*a + d[1]*b) % m != 0 for d in diffs):
                    return (a,b)
        return None
    if n == 3:
        # masks[d3][R] = bitmask of c with (R + d3*c)%m == 0
        masks = _get_masks3(m)
        diffs = []
        for i in range(len(Xl)):
            for j in range(i):
                d = (Xl[i][0]-Xl[j][0], Xl[i][1]-Xl[j][1], Xl[i][2]-Xl[j][2])
                if d != (0,0,0): diffs.append(d)
        # precompute d3==0 constraints and d3!=0 constraints
        zc = [(d[0],d[1]) for d in diffs if d[2] == 0]
        nzc = [(d[0],d[1],d[2]) for d in diffs if d[2] != 0]
        full = (1 << m) - 1
        for a in range(m):
            for b in range(m):
                ok = True
                for d0,d1 in zc:
                    if (d0*a + d1*b) % m == 0:
                        ok = False; break
                if not ok: continue
                bad = 0
                for d0,d1,d2 in nzc:
                    R = (d0*a + d1*b) % m
                    bad |= masks[d2][R]
                    if bad == full:
                        ok = False; break
                if not ok: continue
                for c in range(m):
                    if not (bad >> c) & 1:
                        return (a,b,c)
        return None
    raise ValueError('n>3 not implemented')

def minimal_injective_modulus(X, mstart=None, mlimit=100, n=3):
    m0 = len(X) if mstart is None else mstart
    for m in range(m0, mlimit+1):
        w = injection_witness(X, m, n)
        if w is not None:
            return m, w
    return None, None

def rit_margin(X):
    inv = invariants(X)
    vm = vm_exact(X)
    marg = (inv['n1'] + 1) * vm - 2 * inv['D']
    return marg, vm, inv

def check_injection_direct(X, a, m):
    vals = [sum(u[i]*a[i] for i in range(3)) % m for u in set(X)]
    return len(vals) == len(set(X))
