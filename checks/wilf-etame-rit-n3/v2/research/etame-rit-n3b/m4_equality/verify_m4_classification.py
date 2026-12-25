#!/usr/bin/env python3
"""Exact verifier for m4 direction d2: equality classification and P_d family.

Everything is exact integer arithmetic.  Matching lower bounds are checked
directly by ritlib.verify_matching_certificate; networkx is used only to
propose matchings.  For the analytic P_d family an equality certificate is
proved in REPORT.md, and the verifier checks the structural P_d test plus exact
invariants.  Residue injection uses exact bitmask search / direct verify_map3.

Run from this directory:
    python3 verify_m4_classification.py
Outputs: run_output.txt (shell redirection) and certificate.json.
"""
from __future__ import annotations
import hashlib
import itertools
import json
import math
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "research" / "etame-rit-n3"))
import ritlib as R  # noqa: E402


# ---------------------------------------------------------------------------
# P_d family
# ---------------------------------------------------------------------------
def P_from_d(d):
    """Union of [0,2d+e_i] for i=1,2,3, returned as a frozenset."""
    corners = [
        tuple((2 * d[i] + 1 if i == k else d[i]) for i in range(3))
        for k in range(3)
    ]
    X = set()
    for w in corners:
        for u in itertools.product(*(range(c + 1) for c in w)):
            X.add(u)
    return frozenset(X), corners


def P_from_p(p):
    return P_from_d(tuple(x - 1 for x in p))


def is_Pd(X):
    """Return canonical d if X is exactly P_d up to coordinate permutation."""
    cs = R.corners_of(X)
    if len(cs) != 3:
        return None
    for perm in itertools.permutations(range(3)):
        ds = []
        ok = True
        for coord in range(3):
            vals = [cs[perm[r]][coord] for r in range(3)]
            others = [vals[r] for r in range(3) if r != coord]
            if others[0] != others[1]:
                ok = False
                break
            d = others[0]
            if vals[coord] != 2 * d + 1:
                ok = False
                break
            ds.append(d)
        if ok:
            d = tuple(ds)
            Y, _ = P_from_d(d)
            if Y == frozenset(X):
                return d
    return None


def choose_b(k, L):
    """Find b == 2L+1 (mod 4L) with gcd(b,k)=1 (proof guarantees existence)."""
    base = 2 * L + 1
    for t in range(max(1, k)):
        b = base + 4 * L * t
        if math.gcd(b, k) == 1:
            return b
    raise AssertionError(("no b", k, L))


# ---------------------------------------------------------------------------
# Enumeration helpers
# ---------------------------------------------------------------------------
def direct_covered(X):
    """A directly verified matching certificate, proposed by networkx."""
    covered, matching, loops_used = R.vm_net_certificate(X)
    # vm_net_certificate internally calls verify_matching_certificate.
    return covered


def iterate_n1_3(maxm):
    """Yield (seq, X, m, total_checked) for all |X1|=3 downsets size<=maxm."""
    total = 0
    for seq in R.gen_3d_downsets_max_size(maxm):
        total += 1
        X = R.shape_from_seq(seq)
        if R.n1_of(X) == 3:
            yield seq, X, len(X), total


# ---------------------------------------------------------------------------
# Main checks
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    cert = {}

    # ----- A. Exact P_d invariants on a finite parameter grid -----
    # For m up to ~200 use subset-DP exact vm; larger grid uses direct
    # matching certificates + analytic theorem.  Here all grid points are
    # small enough and vm is computed by subset DP (or networkx exact proposal
    # plus direct verification where |V|>22).
    grid_bad = []
    grid_checked = 0
    max_m_dp = 0
    for d in itertools.product(range(5), repeat=3):
        X, corners = P_from_d(d)
        p = tuple(x + 1 for x in d)
        D = math.prod(p)
        m = len(X)
        assert m == 4 * D
        assert R.n1_of(X) == 3
        assert len(R.corners_of(X)) == 3
        vm_expected = 2 * D - 2
        V, loops, edges = R.graph_data(X)
        assert len(V) == m - 4
        # exact subset DP when V <= 21; otherwise directly verified matching
        # lower bound equals expected and analytic upper bound is in REPORT.md.
        if len(V) <= 21:
            vm = R.vm_subset_dp(X)
            max_m_dp = max(max_m_dp, m)
        else:
            vm = direct_covered(X)
        if vm != vm_expected:
            grid_bad.append((d, p, m, vm, vm_expected))
        assert 4 * vm - 2 * (m - 4) == 0
        grid_checked += 1
    assert not grid_bad, grid_bad[:5]
    cert["P_d_grid"] = {
        "d_coordinates_range": [0, 4],
        "checked": grid_checked,
        "all_margin_zero": True,
        "max_m_subset_dp": max_m_dp,
    }

    # ----- B. Injection theorem for all p with min(p)=1 -----
    # p=(1,k,L), k,L <= 20, explicit map (k, b, 2k) verified.
    inj_checked = 0
    for k in range(1, 21):
        for L in range(1, 21):
            X, _ = P_from_p((1, k, L))
            m = 4 * k * L
            assert len(X) == m
            b = choose_b(k, L)
            assert math.gcd(b, k) == 1
            assert R.verify_map3(X, m, k, b, 2 * k), (k, L, b)
            inj_checked += 1
    cert["min_p_1_injection"] = {
        "k_L_range": [1, 20],
        "checked": inj_checked,
        "all_explicit_maps_verified": True,
    }

    # Diagonal non-injectivity checks (exact exhaustive search): p=(2,2,2),
    # p=(3,3,3).  For p=2 the verifier also checks the analytic sum identity.
    diagonal = {}
    for p in ((2, 2, 2), (3, 3, 3)):
        X, _ = P_from_p(p)
        m = len(X)
        want_map = R.has_inj3(X, m, R.diffs_of(X), want_map=True)
        diagonal[str(p)] = {"m": m, "injective": want_map is not None,
                            "map": list(want_map) if want_map else None}
    assert diagonal["(2, 2, 2)"]["injective"] is False
    assert diagonal["(3, 3, 3)"]["injective"] is False
    # For p=(2,2,2), independently check the analytic sum obstruction.
    X222, _ = P_from_p((2, 2, 2))
    coord_sum = tuple(sum(u[i] for u in X222) for i in range(3))
    assert coord_sum == (32, 32, 32)
    assert all(v % len(X222) == 0 for v in coord_sum)
    cert["diagonal_tests"] = diagonal

    # ----- C. Exhaustive c=3 equality classification, m <= 20 -----
    # For odd m equality M=0 is impossible modulo 4.  For even m:
    #   * a directly verified matching with covered > (m-4)/2 certifies M>0;
    #   * otherwise the shape must be one of the analytic P_d equality shapes.
    c3_total = 0
    c3_count_by_m = Counter()
    c3_noneq_certified = 0
    c3_eq_records = []
    c3_candidate_nonPd = []
    c3_ldots = 0
    for seq, X, m, _ in iterate_n1_3(20):
        c = len(R.corners_of(X))
        if c != 3:
            continue
        c3_total += 1
        c3_count_by_m[m] += 1
        if m % 2 == 1:
            continue
        target = (m - 4) // 2
        covered = direct_covered(X)
        if covered > target:
            c3_noneq_certified += 1
            continue
        # Candidate for equality: must be P_d, for which analytic vm=target.
        d = is_Pd(X)
        if d is None:
            c3_candidate_nonPd.append((m, seq, covered, target))
            continue
        p = tuple(x + 1 for x in d)
        D = math.prod(p)
        assert m == 4 * D and covered == target == 2 * D - 2
        # Also certify injection for these small d because min(p)=1 here.
        assert min(p) == 1
        c3_eq_records.append((m, tuple(sorted(p)), tuple(seq)))
        c3_ldots += 1
    assert not c3_candidate_nonPd, c3_candidate_nonPd[:5]
    # Expected c=3 counts by m (from the complete plane-partition run).
    EXPECTED_C3 = {4: 1, 5: 3, 6: 12, 7: 32, 8: 54, 9: 123, 10: 175,
                   11: 324, 12: 447, 13: 678, 14: 879, 15: 1293,
                   16: 1648, 17: 2211, 18: 2691, 19: 3418, 20: 4291}
    assert dict(c3_count_by_m) == EXPECTED_C3
    # Canonical orbits of equality shapes under S3 coordinate permutations.
    eq_orbits = {}
    for m, p, seq in c3_eq_records:
        X = R.shape_from_slices(seq)
        can = R.canonical_perm(X)
        key = (m, can)
        if key not in eq_orbits:
            eq_orbits[key] = {"m": m, "p": p, "labeled": 0}
        eq_orbits[key]["labeled"] += 1
    orbit_summary = sorted((v["m"], list(v["p"]), v["labeled"])
                           for v in eq_orbits.values())
    expected_orbits = [
        (4, [1, 1, 1], 1),
        (8, [1, 1, 2], 3),
        (12, [1, 1, 3], 3),
        (16, [1, 1, 4], 3),
        (16, [1, 2, 2], 3),
        (20, [1, 1, 5], 3),
    ]
    assert orbit_summary == expected_orbits, orbit_summary
    assert len(c3_eq_records) == 16
    cert["c3_equality_m20"] = {
        "c3_total": c3_total,
        "c3_count_by_m": dict(sorted(c3_count_by_m.items())),
        "even_non_eq_directly_certified": c3_noneq_certified,
        "equality_labeled": len(c3_eq_records),
        "equality_orbits": orbit_summary,
        "all_candidates_are_Pd": True,
    }

    # ----- D. All residue-injective equality shapes, m <= 16 -----
    inj_count = Counter()
    injective_eq_records = []
    injective_noneq_certified = 0
    injective_candidate_non_known = []
    for seq, X, m, _ in iterate_n1_3(16):
        if not R.has_inj3(X, m, R.diffs_of(X)):
            continue
        inj_count[m] += 1
        if m % 2 == 1:
            continue
        target = (m - 4) // 2
        covered = direct_covered(X)
        if covered > target:
            injective_noneq_certified += 1
            continue
        # Equality candidate: must be P_d or the book B4.
        d = is_Pd(X)
        if d is not None:
            p = tuple(sorted(x + 1 for x in d))
            injective_eq_records.append((m, "P", p, tuple(seq)))
            continue
        # Test B4 explicitly by shape equality under a coordinate permutation.
        # Definition in report: pages (i,0,k) and (0,j,k), i+k<=3 or j+k<=3.
        B4 = {(i, 0, k) for i in range(4) for k in range(4 - i)} | \
             {(0, j, k) for j in range(4) for k in range(4 - j)}
        B4 = frozenset(B4)
        assert len(B4) == 16
        # canonical coordinate-permutation comparison
        if R.canonical_perm(X) == R.canonical_perm(B4):
            injective_eq_records.append((m, "B4", (0,), tuple(seq)))
        else:
            injective_candidate_non_known.append((m, seq, covered, target))
    assert not injective_candidate_non_known, injective_candidate_non_known[:5]
    # Expected injective counts known from verify_corner_bound plus m=18..?
    # We only assert <=16 counts.
    EXPECTED_INJ = {4: 1, 5: 6, 6: 18, 7: 43, 8: 91, 9: 165, 10: 273,
                    11: 426, 12: 630, 13: 890, 14: 1269, 15: 1584,
                    16: 2142}
    assert dict(inj_count) == EXPECTED_INJ, dict(inj_count)
    inj_eq_orbits = {}
    for m, kind, p, seq in injective_eq_records:
        X = R.shape_from_slices(seq)
        can = R.canonical_perm(X)
        key = (m, kind, p, can)
        if key not in inj_eq_orbits:
            inj_eq_orbits[key] = [m, kind, list(p), 0]
        inj_eq_orbits[key][3] += 1
    inj_orbit_summary = sorted((v[0], v[1], v[2], v[3])
                               for v in inj_eq_orbits.values())
    expected_inj_orbits = [
        (4, "P", [1, 1, 1], 1),
        (8, "P", [1, 1, 2], 3),
        (12, "P", [1, 1, 3], 3),
        (16, "B4", [0], 3),
        (16, "P", [1, 1, 4], 3),
        (16, "P", [1, 2, 2], 3),
    ]
    assert inj_orbit_summary == expected_inj_orbits, inj_orbit_summary
    assert len(injective_eq_records) == 16
    cert["injective_equality_m16"] = {
        "injective_counts": dict(sorted(inj_count.items())),
        "positive_margin_directly_certified": injective_noneq_certified,
        "equality_labeled": len(injective_eq_records),
        "equality_orbits": inj_orbit_summary,
    }

    # ----- E. Deterministic canonical certificate and hash -----
    cert["elapsed_seconds_note"] = "not part of hashed certificate"
    blob = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode()
    sha = hashlib.sha256(blob).hexdigest()
    out = HERE / "certificate.json"
    out.write_bytes(blob)

    print("P_d grid checked:", cert["P_d_grid"]["checked"],
          "all m=4*prod(p), corners=3, vm=2D-2, margin=0")
    print("min(p)=1 injection maps verified for k,L<=20:",
          cert["min_p_1_injection"]["checked"])
    print("diagonal non-injection:", diagonal)
    print("c=3 shapes size<=20:", c3_total,
          "; even non-equality directly certified:", c3_noneq_certified)
    print("c=3 equality labeled:", len(c3_eq_records),
          "orbits:", orbit_summary)
    print("injective shapes size<=16 counts:", dict(sorted(inj_count.items())))
    print("injective equality labeled:", len(injective_eq_records),
          "orbits:", inj_orbit_summary)
    print("certificate SHA-256:", sha)
    print("ALL M4 CLASSIFICATION CHECKS PASSED (elapsed %.2fs)" %
          (time.time() - t0))


if __name__ == "__main__":
    main()
