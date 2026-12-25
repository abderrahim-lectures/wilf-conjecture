#!/usr/bin/env python3
"""Exact verifier for cylinder (prism) divsets X = Y x [0,c].

All claims use exact integers.  Matching lower bounds are certified by
explicit disjoint matching edges (and loops), checked directly against X.
No floating point is used in any assertion.

Main exact statements checked here for finite ranges:
1. 2D sum graph lemma B(Y): the bipartite graph on two copies of Y with
   y_L--z_R iff y+z in Y has matching number beta >= floor(n/2)+1.
2. Boundary variant B'(Y) with left Y\\{0}, right Y\\Corners(Y) has
   matching number >= beta-1.
3. Odd-c cylinder theorem: for every Y of size n and every odd c=2h+1,
   an explicit matching of G(Y x [0,c]) is built from B and B' matchings
   and verified, with coverage >= 2(h+1)(floor(n/2)+1)-2.
   For |X1|=3 this implies RIT without residue injection, with exact
   positive margin bound 4(h+1)(2 beta - n).
4. Even-c cylinders: explicit matching built from B, B', plus an exactly
   verified matching on the middle layer G_2(Y); the script checks RIT
   for all tested (Y,c) when |X1|=3.
5. Controls/refutations: the naive lower-bound formula (c+1)beta-2 for the
   cylinder matching construction fails at Y=(6,6,4,3), c=2 (construction
   covers 36, predicted 37); and the unlooped sum graph of that Y contains
   an explicit triangle, so a naive bipartiteness proof of the middle-layer
   lemma is impossible.
"""
import hashlib
import itertools
import json
import os
import sys
import time
from functools import lru_cache

try:
    import networkx as nx
except Exception as exc:  # pragma: no cover
    nx = None
    NX_ERR = exc

MAXN = 18          # exhaustive 2D partitions for odd-c theorem
MAXC_ODD = 7       # odd c values tested (1,3,5,7)
MAXN_EVEN = 18     # exhaustive even-c RIT check with middle-layer proposal
MAXC_EVEN = 6      # even c values tested (2,4,6)
EXPECTED_CENSUS_SHA = "6aeab9de8e4fcbaa2187eb27ea30b6e92e53ca4cef6b2e57ddff5c976e8e1766"


# ---------------- 2D partitions / downsets ----------------
@lru_cache(maxsize=None)
def partitions(n, maxpart=None):
    if n == 0:
        return ((),)
    if maxpart is None or maxpart > n:
        maxpart = n
    out = []
    for first in range(maxpart, 0, -1):
        for rest in partitions(n - first, first):
            out.append((first,) + rest)
    return tuple(out)


def pts(part):
    return [(i, j) for i, h in enumerate(part) for j in range(h)]


def corners2(Y):
    S = set(Y)
    return sorted(u for u in Y
                  if (u[0] + 1, u[1]) not in S and (u[0], u[1] + 1) not in S)


# ---------------- exact bipartite matching (self-contained) ----------------
def bip_max_matching(left, right, adj):
    """Exact augmenting-path maximum matching in a finite bipartite graph."""
    matchR = [-1] * len(right)

    def dfs(i, seen):
        for j in adj[i]:
            if seen[j]:
                continue
            seen[j] = True
            if matchR[j] == -1 or dfs(matchR[j], seen):
                matchR[j] = i
                return True
        return False

    for i in range(len(left)):
        dfs(i, [False] * len(right))
    edges = []
    for j, i in enumerate(matchR):
        if i != -1:
            edges.append((i, j))
    return edges


def verify_bip_matching(edges, Y, right_allowed=None, left_allowed=None):
    S = set(Y)
    left_allowed = set(Y if left_allowed is None else left_allowed)
    right_allowed = set(Y if right_allowed is None else right_allowed)
    usedL, usedR = set(), set()
    for y, z in edges:
        assert y in left_allowed and z in right_allowed
        assert (y[0] + z[0], y[1] + z[1]) in S
        assert y not in usedL and z not in usedR
        usedL.add(y); usedR.add(z)
    return len(edges)


def B_matching(Y):
    S = set(Y)
    L = list(Y); R = list(Y)
    idxR = {z: k for k, z in enumerate(R)}
    adj = []
    for y in L:
        adj.append([idxR[z] for z in R
                    if (y[0] + z[0], y[1] + z[1]) in S])
    E = bip_max_matching(L, R, adj)
    edges = [(L[i], R[j]) for i, j in E]
    assert verify_bip_matching(edges, Y) == len(edges)
    return edges


def Bp_matching(Y):
    S = set(Y)
    cor = set(corners2(Y))
    L = [y for y in Y if y != (0, 0)]
    R = [z for z in Y if z not in cor]
    idxR = {z: k for k, z in enumerate(R)}
    adj = []
    for y in L:
        adj.append([idxR[z] for z in R
                    if (y[0] + z[0], y[1] + z[1]) in S])
    E = bip_max_matching(L, R, adj)
    edges = [(L[i], R[j]) for i, j in E]
    assert verify_bip_matching(edges, Y, left_allowed=L,
                               right_allowed=R) == len(edges)
    return edges


# ---------------- loopy graph G(X) and matching certificate ----------------
def graph_data(X):
    X = set(X)
    star = [u for u in X if u != (0, 0, 0)]
    V = set(); loops = set(); edges = set()
    for ai, u in enumerate(star):
        for v in star[ai:]:
            w = (u[0] + v[0], u[1] + v[1], u[2] + v[2])
            if w in X:
                V.add(u); V.add(v)
                if u == v:
                    loops.add(u)
                else:
                    edges.add((u, v) if u < v else (v, u))
    return V, loops, edges


def verify_matching(X, pairs, loops_used=()):
    X = set(X)
    used = set()
    covered = 0
    for u, v in pairs:
        assert u != v
        assert u in X and v in X
        assert u != (0, 0, 0) and v != (0, 0, 0)
        assert (u[0] + v[0], u[1] + v[1], u[2] + v[2]) in X
        assert u not in used and v not in used
        used.add(u); used.add(v); covered += 2
    for u in loops_used:
        assert u in X and u != (0, 0, 0)
        assert (2 * u[0], 2 * u[1], 2 * u[2]) in X
        assert u not in used
        used.add(u); covered += 1
    return covered


def middle_layer_matching(Y):
    """Verified matching/loops in the 2D loopy graph G_2(Y)."""
    S = set(Y)
    V = list(Y)
    loops = {u for u in V if (2 * u[0], 2 * u[1]) in S}
    edges = []
    for a, u in enumerate(V):
        for v in V[a + 1:]:
            if (u[0] + v[0], u[1] + v[1]) in S:
                edges.append((u, v))
    if nx is None:
        raise RuntimeError("networkx unavailable: %s" % (NX_ERR,))
    G = nx.Graph(); G.add_nodes_from(V)
    for u, v in edges:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt:
            G.add_edge(u, v, weight=wt)
    M = nx.max_weight_matching(G, maxcardinality=False) if G.number_of_edges() else set()
    pairs = [(u, v) for u, v in M]
    used = set()
    for u, v in pairs:
        used.add(u); used.add(v)
    loops_used = sorted(u for u in loops if u not in used)
    check = set(); cov = 0
    for u, v in pairs:
        assert u != v and u in S and v in S
        assert (u[0] + v[0], u[1] + v[1]) in S
        assert u not in check and v not in check
        check.add(u); check.add(v); cov += 2
    for u in loops_used:
        assert u in S and (2 * u[0], 2 * u[1]) in S
        assert u not in check
        check.add(u); cov += 1
    return cov, pairs, loops_used


# ---------------- cylinder matching construction ----------------
def cylinder(Y, c):
    return frozenset((i, j, k) for (i, j) in Y for k in range(c + 1))


def n1_of(X):
    return sum(1 for u in X if (u[0] + u[1] + u[2]) == 1)


def build_odd_cylinder_matching(Y, c, MB, MBp):
    assert c % 2 == 1
    h = (c - 1) // 2
    pairs = []
    for y, z in MBp:
        pairs.append(((y[0], y[1], 0), (z[0], z[1], c)))
    for k in range(1, h + 1):
        l = c - k
        for y, z in MB:
            pairs.append(((y[0], y[1], k), (z[0], z[1], l)))
    return pairs


def build_even_cylinder_matching(Y, c, MB, MBp, mid):
    assert c % 2 == 0 and c >= 2
    h = c // 2
    mid_cov, mid_pairs, mid_loops = mid
    pairs = []
    for y, z in MBp:
        pairs.append(((y[0], y[1], 0), (z[0], z[1], c)))
    for k in range(1, h):
        l = c - k
        for y, z in MB:
            pairs.append(((y[0], y[1], k), (z[0], z[1], l)))
    loops_used = []
    for u, v in mid_pairs:
        pairs.append(((u[0], u[1], h), (v[0], v[1], h)))
    for u in mid_loops:
        loops_used.append((u[0], u[1], h))
    return pairs, loops_used


def main():
    t0 = time.time()
    print("== 1. 2D sum-graph matching lemma census (all partitions n<=%d) ==" % MAXN)
    cnt = 0
    per_n = {}
    mid_min_slack = 10**9
    mid_checked = 0
    for n in range(1, MAXN + 1):
        cntn = 0; minb = 10**9; minbp = 10**9; maxb = -1
        for part in partitions(n, n):
            Y = pts(part); cnt += 1; cntn += 1
            MB = B_matching(Y); MBp = Bp_matching(Y)
            beta = len(MB); betap = len(MBp)
            need = n // 2 + 1
            assert beta >= need, ("B bound failed", part, beta, need)
            assert betap >= beta - 1, ("B' bound failed", part, betap, beta)
            minb = min(minb, beta - need)
            minbp = min(minbp, betap - (beta - 1))
            maxb = max(maxb, beta)
            mid_cov = middle_layer_matching(Y)[0]
            assert 2 * mid_cov >= n, ("middle layer L2 failed", part, mid_cov, n)
            mid_min_slack = min(mid_min_slack, 2 * mid_cov - n)
            mid_checked += 1
        assert minb >= 0 and minbp >= 0
        per_n[n] = (cntn, minb, minbp, maxb)
        print("  n=%2d partitions=%3d min(beta-(floor(n/2)+1))=%d min(beta'-(beta-1))=%d max beta=%d"
              % (n, cntn, minb, minbp, maxb))
    print("  total partitions n<=%d: %d; all B/B' certificates verified." % (MAXN, cnt))
    print("  middle-layer L2 census: %d verified matchings, min(2*covered - n) = %d"
          % (mid_checked, mid_min_slack))

    print("== 2. Odd-c cylinders X=Y x [0,c], c in 1,3,5,7, all partitions n<=%d ==" % MAXN)
    checked_odd = 0
    max_margin_bound = -10**9
    min_margin_bound = 10**9
    counts_by_c = {}
    for c in range(1, MAXC_ODD + 1, 2):
        cc = 0
        for n in range(1, MAXN + 1):
            for part in partitions(n, n):
                Y = pts(part)
                MB = B_matching(Y); MBp = Bp_matching(Y)
                beta = len(MB)
                X = cylinder(Y, c); m = len(X)
                pairs = build_odd_cylinder_matching(Y, c, MB, MBp)
                cov = verify_matching(X, pairs)
                h = (c - 1) // 2
                assert cov == 2 * len(MBp) + 2 * h * len(MB)
                assert cov >= 2 * (h + 1) * (n // 2 + 1) - 2
                if n1_of(X) == 3:
                    D = m - 4
                    assert 4 * cov >= 2 * D, ("odd cylinder RIT failed", part, c, cov, D)
                    mb = 4 * (h + 1) * (2 * beta - n)
                    assert 4 * cov - 2 * D >= mb
                    min_margin_bound = min(min_margin_bound, 4 * cov - 2 * D)
                    max_margin_bound = max(max_margin_bound, 4 * cov - 2 * D)
                cc += 1; checked_odd += 1
        counts_by_c[c] = cc
        print("  c=%d: %d explicit cylinder matching certificates verified" % (c, cc))
    print("  total odd-c cylinder certificates: %d" % checked_odd)
    print("  tested |X1|=3 margins: min=%d max=%d (all >=0; analytic bound >=4(h+1))"
          % (min_margin_bound, max_margin_bound))

    print("== 3. Even-c cylinders X=Y x [0,c], c in 2,4,6, all partitions n<=%d ==" % MAXN_EVEN)
    checked_even = 0
    even_min_margin = 10**9
    even_min_slack_mid = 10**9
    for c in range(2, MAXC_EVEN + 1, 2):
        for n in range(1, MAXN_EVEN + 1):
            for part in partitions(n, n):
                Y = pts(part)
                MB = B_matching(Y); MBp = Bp_matching(Y)
                beta = len(MB); betap = len(MBp)
                mid = middle_layer_matching(Y)
                mid_cov = mid[0]
                if 2 * mid_cov < n:
                    raise AssertionError(("middle layer < n/2", part, mid_cov, n))
                even_min_slack_mid = min(even_min_slack_mid, 2 * mid_cov - n)
                X = cylinder(Y, c); m = len(X)
                pairs, loops_used = build_even_cylinder_matching(Y, c, MB, MBp, mid)
                cov = verify_matching(X, pairs, loops_used)
                h = c // 2
                assert cov == 2 * betap + 2 * (h - 1) * beta + mid_cov
                if n1_of(X) == 3:
                    D = m - 4
                    assert 4 * cov >= 2 * D, ("even cylinder RIT failed", part, c, cov, D)
                    even_min_margin = min(even_min_margin, 4 * cov - 2 * D)
                checked_even += 1
        print("  c=%d: all partitions n<=%d passed (explicit matching certificates)" % (c, MAXN_EVEN))
    print("  total even-c cylinder certificates: %d; middle-layer min 2*coh-n = %d"
          % (checked_even, even_min_slack_mid))
    print("  min tested even-c |X1|=3 RIT margin: %d" % even_min_margin)

    print("== 4. Controls / refutations ==")
    part_bad = (6, 6, 4, 3)
    Ybad = pts(part_bad); nbad = len(Ybad)
    MBb = B_matching(Ybad); MBpb = Bp_matching(Ybad)
    betab = len(MBb)
    midb = middle_layer_matching(Ybad)
    c = 2
    Xbad = cylinder(Ybad, c)
    pairsb, loopsb = build_even_cylinder_matching(Ybad, c, MBb, MBpb, midb)
    covb = verify_matching(Xbad, pairsb, loopsb)
    print("  Y=(6,6,4,3): n=%d beta=%d beta'=%d middle_cov=%d" %
          (nbad, betab, len(MBpb), midb[0]))
    print("  c=2 explicit construction coverage=%d; naive pair-bound formula (c+1)beta-2=%d (mismatch %d)"
          % (covb, (c + 1) * betab - 2, (c + 1) * betab - 2 - covb))
    assert covb == 2 * len(MBpb) + midb[0]
    assert covb != (c + 1) * betab - 2
    S = set(Ybad)
    tri = [(0, 3), (1, 2), (2, 0)]
    assert all(u in S for u in tri)
    assert all((2 * u[0], 2 * u[1]) not in S for u in tri)
    for a, b in itertools.combinations(tri, 2):
        assert (a[0] + b[0], a[1] + b[1]) in S
    print("  explicit unlooped triangle in G_2(Y):", tri,
          "with pairwise sums in Y; U not bipartite.")
    p10 = (4, 3, 2, 1); Y10 = pts(p10)
    MB10 = B_matching(Y10); MBp10 = Bp_matching(Y10)
    X10 = cylinder(Y10, 1)
    cov10 = verify_matching(X10, build_odd_cylinder_matching(Y10, 1, MB10, MBp10))
    m10 = len(X10); D10 = m10 - 4
    margin10 = 4 * cov10 - 2 * D10
    bound10 = 4 * (0 + 1) * (2 * len(MB10) - len(Y10))
    print("  staircase Y=(4,3,2,1), c=1: beta=%d cov=%d margin=%d analytic lower bound=%d"
          % (len(MB10), cov10, margin10, bound10))
    assert margin10 == bound10 == 8

    blob = json.dumps({
        "MAXN": MAXN, "MAXC_ODD": MAXC_ODD,
        "MAXN_EVEN": MAXN_EVEN, "MAXC_EVEN": MAXC_EVEN,
        "per_n": {str(k): list(v) for k, v in sorted(per_n.items())},
        "counts_by_c": {str(k): v for k, v in sorted(counts_by_c.items())},
        "checked_odd": checked_odd, "checked_even": checked_even,
        "min_margin_bound": min_margin_bound, "max_margin_bound": max_margin_bound,
        "even_min_slack_mid": even_min_slack_mid,
        "even_min_margin": even_min_margin,
    }, sort_keys=True, separators=(",", ":")).encode()
    sha = hashlib.sha256(blob).hexdigest()
    assert sha == EXPECTED_CENSUS_SHA, ("census hash changed", sha)
    data_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cyl_census.json")
    if os.path.exists(data_path):
        assert open(data_path, "rb").read() == blob, "stored cyl_census.json differs"
    print("  census SHA-256:", sha)
    print("  census json:", blob.decode())
    print("ALL CYLINDER CHECKS PASSED")


if __name__ == "__main__":
    main()
