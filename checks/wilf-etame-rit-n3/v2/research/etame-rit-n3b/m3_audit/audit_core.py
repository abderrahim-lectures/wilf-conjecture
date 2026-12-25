#!/usr/bin/env python3
"""Independent exact utilities for auditing the n=3 RIT base claims.

Written from the definitions only; does not import any repository module.
Exact integer arithmetic throughout.
"""
from functools import lru_cache
import itertools

# ---------- exact 2D/3D downset enumeration ----------
@lru_cache(maxsize=None)
def _parts(n, mx=None):
    if n == 0:
        return ((),)
    if mx is None or mx > n:
        mx = n
    out = []
    for f in range(mx, 0, -1):
        for r in _parts(n - f, f):
            out.append((f,) + r)
    return tuple(out)

@lru_cache(maxsize=None)
def _subparts(part):
    """All 2D downsets contained in Ferrers shape part, as height tuples."""
    L = len(part)
    res = []
    def rec(i, prev, cur):
        if i == L:
            c = list(cur)
            while c and c[-1] == 0:
                c.pop()
            res.append(tuple(c))
            return
        for v in range(min(part[i], prev), -1, -1):
            cur.append(v); rec(i + 1, v, cur); cur.pop()
    if L == 0:
        return ((),)
    rec(0, part[0], [])
    return tuple(res)

def enumerate_downsets(maxm):
    """Yield frozenset X of exponent triples for every nonempty 3-var downset |X|<=maxm, once."""
    def ext(seq, tot):
        yield seq
        rem = maxm - tot
        if rem <= 0:
            return
        for sp in _subparts(seq[-1]):
            sz = sum(sp)
            if 0 < sz <= rem:
                yield from ext(seq + (sp,), tot + sz)
    for sz in range(1, maxm + 1):
        for p in _parts(sz):
            for seq in ext((p,), sz):
                yield shape_of_seq(seq)

def seq_of_shape(X):
    """Canonical slice sequence: k-slices are columns i -> max j+1."""
    if not X:
        return ()
    kmax = max(u[2] for u in X)
    seq = []
    for k in range(kmax + 1):
        pts = [(i, j) for (i, j, kk) in X if kk == k]
        w = max(i for i, j in pts) + 1
        part = []
        for i in range(w):
            js = [j for ii, j in pts if ii == i]
            part.append(max(js) + 1 if js else 0)
        while part and part[-1] == 0:
            part.pop()
        seq.append(tuple(part))
    return tuple(seq)

def shape_of_seq(seq):
    X = set()
    for k, part in enumerate(seq):
        for i, h in enumerate(part):
            for j in range(h):
                X.add((i, j, k))
    return frozenset(X)

def is_downset(X):
    if (0, 0, 0) not in X:
        return False
    for (i, j, k) in X:
        if i and (i - 1, j, k) not in X:
            return False
        if j and (i, j - 1, k) not in X:
            return False
        if k and (i, j, k - 1) not in X:
            return False
    return True

def n_units(X):
    return sum(1 for u in X if u in ((1,0,0),(0,1,0),(0,0,1)))

def deg(u):
    return u[0] + u[1] + u[2]

def corners(X):
    out = []
    for u in X:
        if u == (0,0,0):
            continue
        maximal = True
        for i in range(3):
            v = list(u); v[i] += 1
            if tuple(v) in X:
                maximal = False; break
        if maximal:
            out.append(u)
    return out

# ---------- loopy graph and matching ----------
def graph(X):
    Xs = set(X)
    star = [u for u in Xs if u != (0,0,0)]
    V = set(); loops = set(); edges = set()
    n = len(star)
    for a in range(n):
        u = star[a]
        for b in range(a, n):
            v = star[b]
            w = (u[0]+v[0], u[1]+v[1], u[2]+v[2])
            if w in Xs:
                V.add(u); V.add(v)
                if u == v:
                    loops.add(u)
                else:
                    edges.add((u, v) if u < v else (v, u))
    return V, loops, edges

def matching_covered(V, loops, edges, matching, loops_used):
    """Directly check a proposed matching; raise AssertionError if invalid.
    matching: list of pairs; loops_used: iterable of looped vertices."""
    used = set(); covered = 0
    # create lookup of true edges
    eset = set(edges)
    for (u, v) in matching:
        assert u != v and u in V and v in V and u != (0,0,0) and v != (0,0,0)
        e = (u, v) if u < v else (v, u)
        assert e in eset, ('not true edge', e)
        assert u not in used and v not in used
        used.add(u); used.add(v); covered += 2
    for u in loops_used:
        assert u in loops and u not in used, ('bad loop', u)
        used.add(u); covered += 1
    return covered

def vm_dp_exact(X):
    """Exact maximum covered vertices by subset DP over V (small V only)."""
    V, loops, edges = graph(X)
    allv = sorted(V)
    idx = {u:i for i,u in enumerate(allv)}
    n = len(allv)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        w = (0 if u in loops else 1) + (0 if v in loops else 1)
        if w:
            i, j = idx[u], idx[v]
            adj[i].append((j, w)); adj[j].append((i, w))
    memo = {}
    def dp(mask):
        if mask == 0:
            return 0
        if mask in memo:
            return memo[mask]
        i = (mask & -mask).bit_length() - 1
        best = dp(mask & ~(1 << i))
        m2 = mask & ~(1 << i)
        for j, w in adj[i]:
            if (m2 >> j) & 1:
                val = w + dp(m2 & ~(1 << j))
                if val > best:
                    best = val
        memo[mask] = best
        return best
    return len(loops) + dp((1 << n) - 1)

def vm_greedy_certificate(X):
    """Return (covered, matching, loops_used) from a greedy maximal-weight matching.
    Only self-verifies the resulting certificate (a lower bound on vm)."""
    V, loops, edges = graph(X)
    # weight edges by # nonlooped endpoints
    cand = []
    for (u, v) in edges:
        w = (0 if u in loops else 1) + (0 if v in loops else 1)
        if w > 0:
            cand.append((w, u, v))
    cand.sort(key=lambda t: (-t[0], t[1], t[2]))
    used = set(); matching = []
    for w, u, v in cand:
        if u not in used and v not in used:
            used.add(u); used.add(v); matching.append((u, v))
    loops_used = [u for u in loops if u not in used]
    covered = matching_covered(V, loops, edges, matching, loops_used)
    return covered, matching, loops_used

def vm_lower_bound(X):
    """Return (lb, exact_flag). lb is a certified lower bound; if exact_flag True it is exact."""
    V, loops, edges = graph(X)
    covered, m, lu = vm_greedy_certificate(X)
    if len(V) <= 18:
        ex = vm_dp_exact(X)
        assert covered <= ex
        return ex, True
    return covered, False

# ---------- independent residue-injection test ----------
def inj_bruteforce(X, m):
    """Brute force all (a,b,c) mod m."""
    pts = list(X)
    for a in range(m):
        for b in range(m):
            for c in range(m):
                seen = set()
                ok = True
                for (i,j,k) in pts:
                    r = (a*i + b*j + c*k) % m
                    if r in seen:
                        ok = False; break
                    seen.add(r)
                if ok:
                    return (a,b,c)
    return None

def inj_bitset(X, m):
    """Independent bitmask search: iterate (a,b), compute allowed c by bitsets."""
    pts = list(X)
    diffs = []
    for p in range(len(pts)):
        i1,j1,k1 = pts[p]
        for q in range(p+1, len(pts)):
            i2,j2,k2 = pts[q]
            diffs.append((i1-i2, j1-j2, k1-k2))
    # for each d2 and residue R, bitmask of c with R+d2*c=0 mod m
    tab = {}
    for d2 in set(d[2] for d in diffs):
        masks = [0]*m
        for R in range(m):
            mk = 0
            for c in range(m):
                if (R + d2*c) % m == 0:
                    mk |= 1 << c
            masks[R] = mk
        tab[d2] = masks
    full = (1 << m) - 1
    for a in range(m):
        for b in range(m):
            forb = 0
            ok = True
            for d0,d1,d2 in diffs:
                R = (d0*a + d1*b) % m
                if d2 == 0:
                    if R == 0:
                        ok = False; break
                else:
                    forb |= tab[d2][R]
                    if forb == full:
                        ok = False; break
            if ok:
                free = (~forb) & full
                c = (free & -free).bit_length() - 1
                return (a,b,c)
    return None

def verify_inj(X, m, abc):
    a,b,c = abc
    rs = [(a*i+b*j+c*k) % m for (i,j,k) in X]
    return len(set(rs)) == len(X) == m if len(X) == m else len(set(rs)) == len(X)
