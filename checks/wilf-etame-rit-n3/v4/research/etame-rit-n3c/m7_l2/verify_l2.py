#!/usr/bin/env python3
"""
Exact verifier for Lemma L2 and the strengthened even-cylinder bound.

No floating point is used anywhere.  The script
  * constructs, for every 2D downset (integer partition) of size <= 22,
    the explicit row-reflection matching proving gamma(Y) >= sum_i lambda_{2i};
  * checks the arithmetic strengthening of the even-cylinder margin;
  * builds and directly verifies explicit even-cylinder matchings for all
    |X_1|=3 cylinders with n<=10 and c in {2,4,6};
  * computes by exact subset DP the exact vm of the sharp example
    Y=(2,1), c=2 and c=4, confirming equality with the strengthened bound.
"""
from functools import lru_cache
from collections import OrderedDict
import json

MAX_N = 22
EXPECTED_PARTITION_COUNTS = {
    1: 1, 2: 2, 3: 3, 4: 5, 5: 7, 6: 11, 7: 15, 8: 22, 9: 30,
    10: 42, 11: 56, 12: 77, 13: 101, 14: 135, 15: 176, 16: 231,
    17: 297, 18: 385, 19: 490, 20: 627, 21: 792, 22: 1002,
}


def partitions(n, maxpart=None):
    """All integer partitions of n as nonincreasing positive tuples."""
    if maxpart is None or maxpart > n:
        maxpart = n
    if n == 0:
        yield ()
        return
    for first in range(maxpart, 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def points_of(lam):
    return {(i, j) for i, length in enumerate(lam) for j in range(length)}


def corners_2d(lam):
    h = len(lam)
    return {(i, lam[i] - 1) for i in range(h)
            if i == h - 1 or lam[i] > lam[i + 1]}


def row_matching_2d(lam):
    """
    Return (covered_count, edges, loops), where edges are unordered distinct
    vertex pairs y,z with y+z in Y, and loops are vertices y with 2y in Y.
    This is the matching of Lemma L2 coming from even-indexed row lengths.
    """
    Y = points_of(lam)
    h = len(lam)
    edges = []
    loops = []
    covered = 0
    for i in range((h + 1) // 2):       # exactly the indices with 2*i < h
        m = lam[2 * i]
        assert lam[i] >= m               # prefix of row i exists
        covered += m
        for j in range((m + 1) // 2):
            k = m - 1 - j
            p = (i, j)
            q = (i, k)
            assert p in Y and q in Y
            if j == k:
                assert (2 * i, 2 * j) in Y
                loops.append(p)
            else:
                assert i + i < h
                assert (2 * i, m - 1) in Y
                edges.append((p, q))
    endpoints = []
    for p, q in edges:
        assert p != q
        endpoints.extend((p, q))
    endpoints.extend(loops)
    assert len(endpoints) == len(set(endpoints)) == covered
    return covered, edges, loops


def bipartite_matching(left, right, edge_ok):
    """Exact maximum bipartite matching by Kuhn augmenting paths."""
    match_right = {}

    def augment(a, seen):
        for b in right:
            if b in seen or not edge_ok(a, b):
                continue
            seen.add(b)
            if b not in match_right or augment(match_right[b], seen):
                match_right[b] = a
                return True
        return False

    for a in left:
        augment(a, set())
    return [(a, b) for b, a in match_right.items()]


def even_cylinder_certificate(lam, h):
    """
    Explicitly build and verify the layer-pair matching for X=Y x [0,2h].
    Returns (covered, beta, beta_prime, S, margin, X_size).
    """
    n = sum(lam)
    c = 2 * h
    Y = points_of(lam)
    X = {(i, j, k) for (i, j) in Y for k in range(c + 1)}
    mX = len(X)
    assert mX == (c + 1) * n
    assert (1, 0) in Y and (0, 1) in Y  # exactly |X_1|=3 for c>=2

    left_all = sorted(Y)
    match_B = bipartite_matching(
        left_all, left_all, lambda p, q: (p[0] + q[0], p[1] + q[1]) in Y)
    beta = len(match_B)

    right_Bp = sorted(Y - corners_2d(lam))
    left_Bp = sorted(Y - {(0, 0)})
    match_Bp = bipartite_matching(
        left_Bp, right_Bp, lambda p, q: (p[0] + q[0], p[1] + q[1]) in Y)
    beta_p = len(match_Bp)
    assert beta_p >= beta - 1

    S, g2_edges, g2_loops = row_matching_2d(lam)

    cert_edges = []
    cert_loops = []

    # Endpoint layer pair {0, 2h}, using B'(Y).
    for y, z in match_Bp:
        u = (y[0], y[1], 0)
        v = (z[0], z[1], 2 * h)
        assert u != (0, 0, 0) and v != (0, 0, 0) and u != v
        assert tuple(u[t] + v[t] for t in range(3)) in X
        cert_edges.append((u, v))

    # Interior layer pairs {k, 2h-k}, using B(Y).
    for k in range(1, h):
        for y, z in match_B:
            u = (y[0], y[1], k)
            v = (z[0], z[1], 2 * h - k)
            assert u != (0, 0, 0) and v != (0, 0, 0) and u != v
            assert tuple(u[t] + v[t] for t in range(3)) in X
            cert_edges.append((u, v))

    # Middle layer h, using G_2(Y) row matching.
    for y, z in g2_edges:
        u = (y[0], y[1], h)
        v = (z[0], z[1], h)
        assert u != (0, 0, 0) and v != (0, 0, 0) and u != v
        assert tuple(u[t] + v[t] for t in range(3)) in X
        cert_edges.append((u, v))
    for y in g2_loops:
        u = (y[0], y[1], h)
        assert u != (0, 0, 0)
        assert tuple(2 * u[t] for t in range(3)) in X
        cert_loops.append(u)

    endpoints = []
    for u, v in cert_edges:
        endpoints.extend((u, v))
    endpoints.extend(cert_loops)
    assert len(endpoints) == len(set(endpoints))
    covered = len(endpoints)

    expected = 2 * beta_p + 2 * (h - 1) * beta + S
    assert covered == expected
    assert covered >= 2 * h * beta - 2 + S

    margin = 4 * covered - 2 * (mX - 4)
    lower = 4 * h * (2 * beta - n) + 2 * (2 * S - n)
    assert margin >= lower
    assert margin > 0
    return covered, beta, beta_p, S, margin, mX


def exact_vm_3d(X):
    """Exact maximum vertices covered by a matching (loops allowed), subset DP.
    Uses all nonzero elements as possible vertices; inactive ones are skipped.
    """
    V = sorted(p for p in X if p != (0, 0, 0))
    idx = {p: k for k, p in enumerate(V)}
    Xset = set(X)
    N = len(V)
    loopmask = [False] * N
    neigh = [0] * N
    for a, p in enumerate(V):
        if tuple(2 * p[t] for t in range(3)) in Xset:
            loopmask[a] = True
        mask = 0
        for b, q in enumerate(V):
            if a == b:
                continue
            if tuple(p[t] + q[t] for t in range(3)) in Xset:
                mask |= 1 << b
        neigh[a] = mask

    @lru_cache(maxsize=None)
    def dp(mask):
        if mask == 0:
            return 0
        low = mask & -mask
        a = low.bit_length() - 1
        rest = mask ^ low
        best = dp(rest)  # leave a uncovered
        if loopmask[a]:
            cand = 1 + dp(rest)
            if cand > best:
                best = cand
        nb = neigh[a] & rest
        while nb:
            bit = nb & -nb
            b = bit.bit_length() - 1
            cand = 2 + dp(rest ^ bit)
            if cand > best:
                best = cand
            nb ^= bit
        return best

    return dp((1 << N) - 1)


def main():
    cert = OrderedDict()

    # 1. Exhaustive row-reflection certificate for all 2D downsets n<=22.
    total = 0
    counts = OrderedDict()
    min_slack = None
    min_slack_info = None
    special = None
    for n in range(1, MAX_N + 1):
        cnt = 0
        for lam in partitions(n):
            cnt += 1
            S, edges, loops = row_matching_2d(lam)
            assert 2 * S >= n
            slack = 2 * S - n
            if min_slack is None or slack < min_slack:
                min_slack = slack
                min_slack_info = {"n": n, "lambda": list(lam), "S": S}
            if lam == (6, 6, 4, 3):
                special = {"n": n, "lambda": list(lam), "S": S,
                           "2S_minus_n": 2 * S - n}
        assert cnt == EXPECTED_PARTITION_COUNTS[n]
        counts[str(n)] = cnt
        total += cnt
    assert total == 4507
    assert sum(EXPECTED_PARTITION_COUNTS[n] for n in range(1, 19)) == 1596
    assert special is not None and special["S"] == 10 and special["n"] == 19

    cert["row_matching_exhaustive"] = OrderedDict([
        ("max_n", MAX_N),
        ("total_downsets", total),
        ("cumulative_through_18", 1596),
        ("counts_by_n", counts),
        ("min_2S_minus_n", min_slack),
        ("min_slack_example", min_slack_info),
        ("triangle_control_Y_6_6_4_3", special),
    ])

    # 2. Exact arithmetic identity for the strengthened even-cylinder margin.
    checked_arith = 0
    for n in range(1, 51):
        for beta in range(n // 2 + 1, n + 1):
            for S in range((n + 1) // 2, n + 1):
                for h in range(1, 11):
                    lhs = (4 * (2 * h * beta - 2 + S)
                           - 2 * ((2 * h + 1) * n - 4))
                    rhs = 4 * h * (2 * beta - n) + 2 * (2 * S - n)
                    assert lhs == rhs
                    assert lhs >= 0
                    checked_arith += 1
    cert["margin_identity_checks"] = checked_arith

    # 3. Explicit even-cylinder matchings for n<=10, c=2,4,6.
    cyl_checks = 0
    cyl_min_margin = None
    cyl_min_info = None
    for n in range(1, 11):
        for lam in partitions(n):
            if len(lam) < 2 or lam[0] < 2:
                continue  # not |X_1|=3
            for h in (1, 2, 3):
                covered, beta, beta_p, S, margin, mX = \
                    even_cylinder_certificate(lam, h)
                cyl_checks += 1
                if cyl_min_margin is None or margin < cyl_min_margin:
                    cyl_min_margin = margin
                    cyl_min_info = {"lambda": list(lam), "c": 2 * h,
                                    "covered": covered, "beta": beta,
                                    "S": S, "margin": margin, "m": mX}
    cert["even_cylinder_certificates"] = OrderedDict([
        ("n_max", 10), ("heights", [2, 4, 6]),
        ("count", cyl_checks),
        ("min_margin", cyl_min_margin),
        ("min_margin_example", cyl_min_info),
    ])

    # 4. Exact sharpness example Y=(2,1), c=2 and c=4.
    sharp = []
    Y21 = points_of((2, 1))
    for h in (1, 2):
        c = 2 * h
        X = {(i, j, k) for (i, j) in Y21 for k in range(c + 1)}
        exact = exact_vm_3d(X)
        assert exact == 4 * h
        mX = len(X)
        margin = 4 * exact - 2 * (mX - 4)
        assert margin == 4 * h + 2
        cov, beta, beta_p, S, cmargin, _ = even_cylinder_certificate((2, 1), h)
        assert cov == exact and cmargin == margin
        assert beta == 2 and S == 2
        sharp.append(OrderedDict([
            ("lambda", [2, 1]), ("c", c), ("m", mX),
            ("exact_vm", exact), ("beta", beta), ("S", S),
            ("margin", margin), ("lower_bound_margin", 4 * h + 2),
        ]))
    cert["sharp_examples"] = sharp

    payload = json.dumps(cert, indent=2, sort_keys=False) + "\n"
    with open("certificate.json", "w", encoding="utf-8") as f:
        f.write(payload)

    print("LEMMA L2 EXACT VERIFICATION PASSED")
    print("downsets n<=%d: %d (through n=18: 1596)" % (MAX_N, total))
    print("minimum of 2S-n over n<=%d: %d at %s" %
          (MAX_N, min_slack, min_slack_info))
    print("Y=(6,6,4,3): S=%d, 2S-n=%d" % (special["S"], special["2S_minus_n"]))
    print("margin arithmetic identities checked:", checked_arith)
    print("even cylinder certificates:", cyl_checks,
          "minimum certified margin:", cyl_min_margin)
    print("sharp Y=(2,1): c=2 vm=%d margin=%d; c=4 vm=%d margin=%d" %
          (sharp[0]["exact_vm"], sharp[0]["margin"],
           sharp[1]["exact_vm"], sharp[1]["margin"]))


if __name__ == "__main__":
    main()
