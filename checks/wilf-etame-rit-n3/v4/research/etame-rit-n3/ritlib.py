#!/usr/bin/env python3
"""Exact utilities for RIT on 3-variable monomial downsets.

All arithmetic is exact integer arithmetic.  Matching numbers are computed
either by an explicit verified matching certificate (networkx only proposes
the matching; every proposed matching is checked directly) or by exact
subset DP.  Residue injection is decided by an exact bitmask search over
(a,b,c) in (Z/mZ)^3, cross-checked against brute triple enumeration on
small controls.
"""
from functools import lru_cache
import itertools

# ---------- 2D partitions and 3D downsets ----------
@lru_cache(maxsize=None)
def partitions(n, maxpart=None):
    """Tuple of all nonincreasing positive tuples summing to n."""
    if n == 0:
        return ((),)
    if maxpart is None or maxpart > n:
        maxpart = n
    out = []
    for first in range(maxpart, 0, -1):
        for rest in partitions(n - first, first):
            out.append((first,) + rest)
    return tuple(out)

@lru_cache(maxsize=None)
def _subpartitions(part):
    """All 2D downsets (column-height tuples, trailing zeros trimmed) contained
    in the 2D Ferrers shape part."""
    res = []
    L = len(part)
    def rec(i, prev, cur):
        if i == L:
            cc = list(cur)
            while cc and cc[-1] == 0:
                cc.pop()
            res.append(tuple(cc))
            return
        mx = min(part[i], prev)
        for v in range(mx, -1, -1):
            cur.append(v); rec(i + 1, v, cur); cur.pop()
    rec(0, part[0] if L else 0, [])
    return tuple(res)

def subpartitions(part):
    return _subpartitions(tuple(part))

def gen_3d_downsets_max_size(maxm):
    """Yield every nonempty 3-variable downset of size <= maxm exactly once,
    as a tuple of nonempty 2D slices (partitions), slice k = exponent of z."""
    def extend(seq, tot):
        yield seq
        rem = maxm - tot
        if rem <= 0:
            return
        for sp in subpartitions(seq[-1]):
            sz = sum(sp)
            if 0 < sz <= rem:
                yield from extend(seq + (sp,), tot + sz)
    for sz in range(1, maxm + 1):
        for p in partitions(sz):
            yield from extend((p,), sz)

def shape_from_seq(seq):
    """Set of exponent triples from a slice sequence."""
    X = set()
    for k, part in enumerate(seq):
        for i, h in enumerate(part):
            for j in range(h):
                X.add((i, j, k))
    return frozenset(X)

def shape_from_slices(seq):
    return set(shape_from_seq(seq))

def is_divset(X):
    """Divisor-closed iff it contains 0 and every immediate predecessor u-e_i (u_i>0) of u in X lies in X."""
    Xset = set(X)
    if (0, 0, 0) not in Xset:
        return False
    for (i, j, k) in Xset:
        if i > 0 and (i - 1, j, k) not in Xset:
            return False
        if j > 0 and (i, j - 1, k) not in Xset:
            return False
        if k > 0 and (i, j, k - 1) not in Xset:
            return False
    return True

def n1_of(X):
    return sum(1 for u in X if sum(u) == 1)

def corners_of(X):
    Xset = set(X)
    out = []
    for u in Xset:
        if u == (0, 0, 0):
            continue
        if all((u[0] + (i == 0), u[1] + (i == 1), u[2] + (i == 2)) not in Xset
               for i in range(3)):
            out.append(u)
    return out

def macmahon_coeffs(N):
    """Coefficients of prod_{k>=1}(1-q^k)^(-k) up to q^N (plane partitions)."""
    c = [0] * (N + 1)
    c[0] = 1
    for k in range(1, N + 1):
        for _ in range(k):
            for n in range(k, N + 1):
                c[n] += c[n - k]
    return c

# ---------- loopy graph G(X) and vm ----------
def graph_data(X):
    """Return (V, loops, edges) for the loopy graph G(X)."""
    Xset = set(X)
    star = [u for u in Xset if u != (0, 0, 0)]
    V = set(); loops = set(); edges = set()
    for ai, u in enumerate(star):
        for v in star[ai:]:
            w = (u[0] + v[0], u[1] + v[1], u[2] + v[2])
            if w in Xset:
                V.add(u); V.add(v)
                if u == v:
                    loops.add(u)
                else:
                    edges.add((u, v) if u < v else (v, u))
    return V, loops, edges

def vm_subset_dp(X):
    """Exact vertex-maximal matching number by subset DP over V.
    vm = |loops| + max over true matchings M of sum_{uv in M}(1_{u nonloop}+1_{v nonloop})."""
    V, loops, edges = graph_data(X)
    allv = sorted(V)
    n = len(allv)
    # weighted adjacency; edge weights count non-looped endpoints
    adj = [[] for _ in range(n)]
    for u, v in edges:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt:
            i, j = allv.index(u), allv.index(v)
            adj[i].append((j, wt)); adj[j].append((i, wt))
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
    return len(loops) + dp((1 << n) - 1)

def verify_matching_certificate(X, matching, loops_used=None):
    """Directly verify a proposed true-edge matching plus optional explicit loops.
    Returns the number of distinct vertices covered.  Only used to certify
    lower bounds, so no maximality assumption is made."""
    Xset = set(X)
    used = set()
    covered = 0
    pair_list = list(matching)
    for u, v in pair_list:
        assert u != v and u in Xset and v in Xset and u != (0, 0, 0) and v != (0, 0, 0)
        assert u != (0, 0, 0) and v != (0, 0, 0)
        assert (u[0] + v[0], u[1] + v[1], u[2] + v[2]) in Xset
        assert u not in used and v not in used
        used.add(u); used.add(v); covered += 2
    if loops_used is not None:
        for u in loops_used:
            assert (2 * u[0], 2 * u[1], 2 * u[2]) in Xset
            assert u not in used
            used.add(u); covered += 1
    return covered

def vm_net_certificate(X):
    """Use networkx max_weight_matching as a *proposal* routine, then build
    and directly verify a vertex-disjoint matching + loops covering `covered`
    vertices.  Returns (covered, matching, loops_used) where covered is a
    certified lower bound on vm(G(X))."""
    import networkx as nx
    V, loops, edges = graph_data(X)
    G = nx.Graph()
    G.add_nodes_from(V)
    for u, v in edges:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt:
            G.add_edge(u, v, weight=wt)
    M = nx.max_weight_matching(G, maxcardinality=False) if G.number_of_edges() else set()
    matching = []
    used = set()
    for u, v in M:
        matching.append((u, v));
        used.add(u); used.add(v)
    # cover looped vertices not incident to matching by loops
    loops_used = sorted(u for u in loops if u not in used)
    # verify direct matching certificate
    covered = verify_matching_certificate(X, matching, loops_used)
    # sanity: covered equals |loops| + sum weights over matching
    wt_sum = sum((0 if u in loops else 1) + (0 if v in loops else 1) for u, v in matching)
    assert covered == len(loops) + wt_sum
    return covered, matching, loops_used

# ---------- exact residue injection tests ----------
_mask_cache = {}

def masks_for(m):
    if m in _mask_cache:
        return _mask_cache[m]
    masks = [[0] * m for _ in range(m)]
    for d in range(m):
        for R in range(m):
            mk = 0
            for c in range(m):
                if (R + d * c) % m == 0:
                    mk |= 1 << c
            masks[d][R] = mk
    _mask_cache[m] = masks
    return masks

def diffs_of(X):
    Xl = list(X)
    L = len(Xl)
    return [(Xl[u][0] - Xl[v][0], Xl[u][1] - Xl[v][1], Xl[u][2] - Xl[v][2])
            for u in range(L) for v in range(u + 1, L)]

def has_inj3(X, m, diffs=None, want_map=False):
    """Exact existence of (a,b,c) in (Z/mZ)^3 with a*i+b*j+c*k distinct on X."""
    if diffs is None:
        diffs = diffs_of(X)
    masks = masks_for(m)
    full = (1 << m) - 1
    for a in range(m):
        for b in range(m):
            bad = 0
            ok = True
            for d0, d1, d2 in diffs:
                R = (d0 * a + d1 * b) % m
                if d2 == 0:
                    if R == 0:
                        ok = False; break
                else:
                    bad |= masks[d2][R]
                    if bad == full:
                        ok = False; break
            if ok:
                if not want_map:
                    return True
                free = (~bad) & full
                c = (free & -free).bit_length() - 1
                return (a, b, c)
    return None if want_map else False

def verify_map3(X, m, a, b, c):
    return len({(i * a + j * b + k * c) % m for (i, j, k) in X}) == len(X)

def brute_has_inj3(X, m, want_map=False):
    """Brute-force enumeration of all (a,b,c) in (Z/mZ)^3."""
    for a in range(m):
        for b in range(m):
            for c in range(m):
                if verify_map3(X, m, a, b, c):
                    return (a, b, c) if want_map else True
    return None if want_map else False

def has_inj2(X, m, want_map=False):
    Xl = list(X)
    diffs = [(Xl[u][0] - Xl[v][0], Xl[u][1] - Xl[v][1])
             for u in range(len(Xl)) for v in range(u + 1, len(Xl))]
    for a in range(m):
        for b in range(m):
            if all((d0 * a + d1 * b) % m != 0 for d0, d1 in diffs):
                return (a, b) if want_map else True
    return None if want_map else False

def canonical_perm(X):
    """Canonical representative of a 3-variable shape under S3 coordinate perms."""
    reps = []
    for p in itertools.permutations(range(3)):
        Y = tuple(sorted(tuple(u[p[i]] for i in range(3)) for u in X))
        reps.append(Y)
    return min(reps)
