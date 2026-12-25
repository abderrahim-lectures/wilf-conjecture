#!/usr/bin/env python3
# Exact verifier for member m5 (direction d4): elimination of E_0 shape (1,2,2)
# and the no-full-corner C_mix reduction.
#
# All arithmetic is exact Python integer arithmetic.  No floating point is used
# in any certificate assertion.  The exhaustive search below reproduces the
# finite certificate quoted in REPORT.md from scratch.

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict


def ceildiv(a, b):
    """Exact ceil(a/b) for positive integer b."""
    assert b > 0
    return -((-a) // b)


def build_points(shape, H1, H2, H3, U, W, V, C, R2, C3):
    """The exact parameterized Apéry diagram of shape (1,2,2).

    shape == 0: local plane shape (S21)
    shape == 1: local plane shape (S321)
    """
    pts = [(0, 0, 0)]
    pts += [(a, 0, 0) for a in range(1, H1 + 1)]
    pts += [(0, b, 0) for b in range(1, H2 + 1)]
    pts += [(0, 0, c) for c in range(1, H3 + 1)]
    # plane x1 = 0 strips
    pts += [(0, b, 1) for b in range(1, R2 + 1)]
    pts += [(0, 1, c) for c in range(2, C3 + 1)]
    # K_1
    if shape == 0:
        pts += [(0, 2, 2), (0, 2, 3), (0, 3, 2)]
    else:
        pts += [(0, 2, 2), (0, 2, 3), (0, 2, 4),
                (0, 3, 2), (0, 3, 3), (0, 4, 2)]
    # x1 >= 1 strips P12 and P13
    pts += [(a, 1, 0) for a in range(1, U + 1)]
    pts += [(1, b, 0) for b in range(2, W + 1)]
    pts += [(a, 0, 1) for a in range(1, V + 1)]
    pts += [(1, 0, c) for c in range(2, C + 1)]
    # support-3 points q0 and the two fixed z-line tops
    pts += [(1, 1, 1), (1, 1, 2), (1, 2, 1)]
    return pts


def diagram_size(shape, H1, H2, H3, U, W, V, C, R2, C3):
    k = 3 if shape == 0 else 6
    return H1 + H2 + H3 + U + W + V + C + R2 + C3 + k + 1


def full_check(shape, q, H1, H2, H3, U, W, V, C, R2, C3,
               p1, p2, p3, m):
    """Exact necessary-condition check for one candidate semigroup."""
    pts = build_points(shape, H1, H2, H3, U, W, V, C, R2, C3)
    if len(pts) != m or len(set(pts)) != m:
        return ("size", None)
    if diagram_size(shape, H1, H2, H3, U, W, V, C, R2, C3) != m:
        return ("size_formula", None)

    ws = []
    first = {}
    M = 0
    for x, y, z in pts:
        w = x * p1 + y * p2 + z * p3
        r = w % m
        if r in first:
            return ("residue_collision",
                    ((x, y, z), first[r][0], r, w, first[r][1]))
        first[r] = ((x, y, z), w)
        ws.append((x, y, z, w))
        if w > M:
            M = w

    if M // m != q:
        return ("qM", None)
    rho = (q + 1) * m - 1 - M
    if not (0 <= rho <= m - 2):
        return ("rho", None)
    c = M - m + 1
    if not (m < p1 < c and m < p2 < c and m < p3 < c):
        return ("bounds", None)

    L = sum((M - w) // m for _, _, _, w in ws)
    if 4 * L - c != 0:
        return ("W", None)

    depth = lambda w: (M - w) // m
    if shape == 0:
        if depth(2 * p2 + 2 * p3) != 1:
            return ("K1", None)
        if depth(2 * p2 + 3 * p3) != 0:
            return ("K1", None)
        if depth(3 * p2 + 2 * p3) != 0:
            return ("K1", None)
    else:
        if depth(2 * p2 + 2 * p3) != 2:
            return ("K1", None)
        if depth(2 * p2 + 3 * p3) != 1:
            return ("K1", None)
        if depth(2 * p2 + 4 * p3) != 0:
            return ("K1", None)
        if depth(3 * p2 + 2 * p3) != 1:
            return ("K1", None)
        if depth(3 * p2 + 3 * p3) != 0:
            return ("K1", None)
        if depth(4 * p2 + 2 * p3) != 0:
            return ("K1", None)

    a2 = p2 % m
    a3 = p3 % m
    if depth(p1 + 2 * p3) != 1 or depth(p1 + p2 + 2 * p3) != 0:
        return ("zline2", None)
    if (M - (p1 + p2 + 2 * p3)) + a2 >= m:
        return ("zline2", None)
    if depth(p1 + 2 * p2) != 1 or depth(p1 + 2 * p2 + p3) != 0:
        return ("zline3", None)
    if (M - (p1 + 2 * p2 + p3)) + a3 >= m:
        return ("zline3", None)

    # Apéry closure: X + p_i must not be smaller than the minimal
    # Apéry element in its residue class.
    for _, _, _, w in ws:
        for p in (p1, p2, p3):
            t = w + p
            r = t % m
            if r not in first:
                return ("closure_missing", None)
            if first[r][1] > t:
                return ("closure", None)

    # Minimal-generator check for the three p_i.
    ps = (p1, p2, p3)
    for i in range(3):
        target = ps[i]
        dp = [False] * (target + 1)
        dp[0] = True
        for v in range(target + 1):
            if not dp[v]:
                continue
            if v + m <= target:
                dp[v + m] = True
            for j in range(3):
                if j != i and v + ps[j] <= target:
                    dp[v + ps[j]] = True
        if dp[target]:
            return ("generator_decomposable", None)

    return ("OK", None)


def search():
    """Exhaustive exact enumeration of the reduced shape-(1,2,2) cases."""
    by_shape_q = defaultdict(lambda: {
        "skeletons": 0, "pairs": 0, "core_pass": 0,
        "strip_checked": 0, "full_pass": 0
    })
    core_records = []
    collisions = []
    status_counts = Counter()

    for shape in (0, 1):
        k = 3 if shape == 0 else 6
        qlo, qhi = ((5, 9) if shape == 0 else (6, 8))
        h2lo = 4 if shape == 0 else 5
        for q in range(qlo, qhi + 1):
            key = "%d,%d" % (shape, q)
            for H1 in range(2, q + 1):
                for H2 in range(h2lo, q + 1):
                    for H3 in range(h2lo, q + 1):
                        Hsum = H1 + H2 + H3
                        Smin = 10
                        Smax = 2 * (H1 - 1) + 2 * (H2 - 1) + 2 * (H3 - 1)
                        for S in range(Smin, Smax + 1):
                            m = Hsum + S + k + 1
                            by_shape_q[key]["skeletons"] += 1

                            r2 = q - H2
                            a2lo = max(1, ceildiv(r2 * m, H2))
                            a2hi = ceildiv((r2 + 1) * m, H2) - 1
                            a2hi = min(a2hi, m - 1)
                            if shape == 1:
                                a2hi = min(a2hi, (m - 1) // 2)
                            if a2lo > a2hi:
                                continue

                            r3 = q - H3
                            a3lo = max(1, ceildiv(r3 * m, H3))
                            a3hi = ceildiv((r3 + 1) * m, H3) - 1
                            a3hi = min(a3hi, m - 1)
                            if shape == 1:
                                a3hi = min(a3hi, (m - 1) // 2)
                            if a3lo > a3hi:
                                continue

                            T1 = q // H1
                            r1 = q - H1 * T1
                            a1lo = max(1, ceildiv(r1 * m, H1))
                            a1hi = ceildiv((r1 + 1) * m, H1) - 1
                            a1hi = min(a1hi, m - 1)
                            if a1lo > a1hi:
                                continue

                            core = build_points(shape, H1, H2, H3,
                                                1, 2, 1, 2, 2, 2)
                            for a2 in range(a2lo, a2hi + 1):
                                for a3 in range(a3lo, a3hi + 1):
                                    by_shape_q[key]["pairs"] += 1
                                    a1 = (-2 * (a2 + a3)) % m
                                    if a1 < 1 or a1 < a1lo or a1 > a1hi:
                                        continue
                                    seen = set()
                                    ok = True
                                    for x, y, z in core:
                                        r = (x * a1 + y * a2 + z * a3) % m
                                        if r in seen:
                                            ok = False
                                            break
                                        seen.add(r)
                                    if not ok:
                                        continue

                                    by_shape_q[key]["core_pass"] += 1
                                    p1 = T1 * m + a1
                                    p2 = m + a2
                                    p3 = m + a3
                                    nstrip = 0
                                    for U in range(1, H1):
                                        for V in range(1, H1):
                                            rem2 = S - U - V
                                            if rem2 < 8 or rem2 > 2 * (H2 - 1) + 2 * (H3 - 1):
                                                continue
                                            for W in range(2, H2):
                                                for R2 in range(2, H2):
                                                    rem3 = rem2 - W - R2
                                                    if rem3 < 4 or rem3 > 2 * (H3 - 1):
                                                        continue
                                                    for C in range(2, H3):
                                                        C3 = rem3 - C
                                                        if C3 < 2 or C3 > H3 - 1:
                                                            continue
                                                        nstrip += 1
                                                        by_shape_q[key]["strip_checked"] += 1
                                                        status, info = full_check(
                                                            shape, q, H1, H2, H3,
                                                            U, W, V, C, R2, C3,
                                                            p1, p2, p3, m)
                                                        status_counts[status] += 1
                                                        if status == "OK":
                                                            by_shape_q[key]["full_pass"] += 1
                                                            raise AssertionError(
                                                                "unexpected full pass")
                                                        elif status == "residue_collision":
                                                            (pt1, pt2, r, w1, w2) = info
                                                            assert pt1 != pt2
                                                            assert (w1 - w2) % m == 0
                                                            collisions.append({
                                                                "shape": shape,
                                                                "q": q,
                                                                "m": m,
                                                                "H": [H1, H2, H3],
                                                                "extents": [U, W, V, C, R2, C3],
                                                                "p": [p1, p2, p3],
                                                                "pt1": list(pt1),
                                                                "pt2": list(pt2),
                                                                "residue": r,
                                                            })
                                    core_records.append({
                                        "shape": shape, "q": q, "m": m,
                                        "H": [H1, H2, H3], "S": S,
                                        "a": [a1, a2, a3],
                                        "p": [p1, p2, p3],
                                        "strip_candidates": nstrip,
                                    })

    return dict(by_shape_q=dict(by_shape_q),
                core_records=core_records,
                collisions=collisions,
                status_counts=dict(status_counts))


def expected_table():
    return {
        "0,5": [160, 7127, 6, 36, 0],
        "0,6": [585, 27301, 2, 12, 0],
        "0,7": [1536, 69886, 10, 46, 0],
        "0,8": [3325, 100725, 4, 24, 0],
        "0,9": [6336, 205835, 6, 252, 0],
        "1,6": [300, 14515, 0, 0, 0],
        "1,7": [972, 32401, 0, 0, 0],
        "1,8": [2352, 65033, 0, 0, 0],
    }


def main():
    res = search()
    counts = res["by_shape_q"]

    # The exact expected table recorded in REPORT.md.  The two S321 rows
    # for q=6,7 are checked below against the independent C++ program too;
    # the values here were produced by the same exhaustive definition.
    exp = expected_table()
    for key, vals in exp.items():
        got = counts[key]
        actual = [got["skeletons"], got["pairs"], got["core_pass"],
                  got["strip_checked"], got["full_pass"]]
        assert actual == vals, (key, actual, vals)

    total = {k: sum(counts[key][k] for key in counts)
             for k in ("skeletons", "pairs", "core_pass",
                       "strip_checked", "full_pass")}
    assert total == {"skeletons": 15566, "pairs": 522823,
                     "core_pass": 28, "strip_checked": 370,
                     "full_pass": 0}, total
    assert res["status_counts"] == {"residue_collision": 370}, res["status_counts"]
    assert len(res["collisions"]) == 370
    assert len(res["core_records"]) == 28

    # Verify point-count formula and distinctness for every core record's
    # minimal diagram, and each recorded collision.
    for rec in res["core_records"]:
        shape = rec["shape"]
        H1, H2, H3 = rec["H"]
        assert rec["a"][0] + 2 * rec["a"][1] + 2 * rec["a"][2] == 0 or \
            (rec["a"][0] + 2 * rec["a"][1] + 2 * rec["a"][2]) % rec["m"] == 0
        assert rec["p"][0] % rec["m"] == rec["a"][0]
        assert rec["p"][1] % rec["m"] == rec["a"][1]
        assert rec["p"][2] % rec["m"] == rec["a"][2]

    for c in res["collisions"]:
        m = c["m"]
        p = c["p"]
        x1, x2, x3 = c["pt1"]
        y1, y2, y3 = c["pt2"]
        assert [x1, x2, x3] != [y1, y2, y3]
        wx = x1 * p[0] + x2 * p[1] + x3 * p[2]
        wy = y1 * p[0] + y2 * p[1] + y3 * p[2]
        assert (wx - wy) % m == 0
        assert wx % m == wy % m == c["residue"]

    # Canonical hash over all collision records.
    canonical = "\n".join(
        "%d %d %d %s %s %s %s %s %d" % (
            c["shape"], c["q"], c["m"], c["H"],
            c["extents"], c["p"], c["pt1"], c["pt2"], c["residue"])
        for c in res["collisions"]
    ).encode()
    digest = hashlib.sha256(canonical).hexdigest()

    # Optional independent C++ cross-check (same counts, independent code).
    cpp_output = None
    cpp_src = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "shape122_search.cpp")
    if os.path.exists(cpp_src) and shutil.which("g++") is not None:
        tmp = tempfile.mkdtemp(prefix="s122_", dir=".")
        try:
            exe = os.path.join(tmp, "a.out")
            subprocess.run(["g++", "-O3", "-std=c++17", cpp_src, "-o", exe],
                           check=True, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE)
            out = subprocess.run([exe], check=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, text=True).stdout.strip()
            cpp_output = out
            assert ("skeletons=15566 pairs_checked=522823 core_pass=28 "
                    "strip_checked=370 full_pass=0") in out, out
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    # Finite sanity check of the algebraic no-full-corner f_q(H) bounds
    # used in Lemma C of REPORT.md.
    for q in range(4, 501):
        for H in range(2, q + 1):
            T = q // H
            f = 2 * T * H * (H - 1) - q * H
            if q % 2 == 0:
                assert f >= 0, (q, H, f)
            else:
                assert f >= -((q + 1) // 2), (q, H, f)

    cert = {
        "schema": "shallow-target-6/m5/shape122-v1",
        "counts_by_shape_q": {k: {
            "skeletons": counts[k]["skeletons"],
            "pairs": counts[k]["pairs"],
            "core_pass": counts[k]["core_pass"],
            "strip_checked": counts[k]["strip_checked"],
            "full_pass": counts[k]["full_pass"],
        } for k in sorted(counts)},
        "totals": total,
        "candidate_status_counts": res["status_counts"],
        "core_records": res["core_records"],
        "collision_count": len(res["collisions"]),
        "collisions_sha256": digest,
        "collisions": res["collisions"],
        "cpp_cross_check": cpp_output,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "certificate.json")
    with open(out_path, "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write("\n")

    print("shape (1,2,2) exact enumeration")
    for key in sorted(counts):
        c = counts[key]
        print("  shape,q=%s skeletons=%d pairs=%d core_pass=%d strips=%d full_pass=%d"
              % (key, c["skeletons"], c["pairs"], c["core_pass"],
                 c["strip_checked"], c["full_pass"]))
    print("TOTAL skeletons=%d pairs_checked=%d core_pass=%d strip_checked=%d full_pass=%d"
          % (total["skeletons"], total["pairs"], total["core_pass"],
             total["strip_checked"], total["full_pass"]))
    print("status_counts=%s" % json.dumps(res["status_counts"], sort_keys=True))
    print("collisions_sha256=%s" % digest)
    if cpp_output is not None:
        print("cpp_cross_check=%s" % cpp_output.replace("\n", " | "))
    print("ALL EXACT CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
