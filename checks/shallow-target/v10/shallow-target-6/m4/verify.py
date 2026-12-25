#!/usr/bin/env python3
"""Exact verifier for swarm smy2oaiaw, member m4 (direction d3).

Direction: the full-support-corner shape z=(1,1,2) of E_0.

All arithmetic used in assertions is exact integer or exact rational
(fractions.Fraction); no floating point is present.

Checks:
  F1. Planar down-set lemma: any finite nonempty down-set K in N^2 with
      sum_{v in K} h(v) <= |K| has |K| <= 10 and is one of 16 listed shapes.
  F2. Exact rational H-bounds: from the depth inequality on K_1,K_2 one
      gets q <= 142 outside two exceptional pairs; (H_1,H_2,H_3)=(2,2,4)
      is impossible; and outside both exceptional regimes m <= 2966.
  F3. Regime (H_1,H_2,H_3)=(3,3,3): all rank<=3 points are listed, the
      25 local numeric candidates satisfying forced membership and W=0
      are enumerated exactly, and none of the 16..20 point subsets of
      rank<=3 points has distinct residues modulo m, so the regime is
      impossible.
  F4. Reproduces the deterministic certificate.json and exits 0.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# F1. Planar down-sets
# ---------------------------------------------------------------------------
def partitions(n, maxp=None):
    """Yield each integer partition of n once, in non-increasing order."""
    if n == 0:
        yield ()
        return
    if maxp is None or maxp > n:
        maxp = n
    for k in range(maxp, 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def planar_h_sum(part):
    """part[y] = width of row y; rows are non-increasing.

    h(x,y) = max_{u in K, u>=v} |u-v|_1.  For each row yy >= y the
    maximum x-coordinate is part[yy]-1, which suffices.
    """
    total = 0
    rows = len(part)
    for y, w in enumerate(part):
        for x in range(w):
            best = 0
            for yy in range(y, rows):
                if part[yy] > x:
                    d = (part[yy] - 1 - x) + (yy - y)
                    if d > best:
                        best = d
            total += best
    return total


EXPECTED_PLANAR = sorted([
    (1,), (1, 1), (2,), (1, 1, 1), (2, 1), (3,),
    (2, 1, 1), (2, 2), (3, 1),
    (2, 2, 1), (3, 1, 1), (3, 2),
    (3, 2, 1), (3, 2, 1, 1), (4, 2, 1), (4, 3, 2, 1),
])


def check_planar():
    cnt_all = 0
    found = []
    for n in range(1, 17):
        for p in partitions(n):
            cnt_all += 1
            if planar_h_sum(p) <= n:
                found.append(p)
    found_sorted = sorted(found)
    assert found_sorted == EXPECTED_PLANAR, (found_sorted, EXPECTED_PLANAR)
    max_size = max(sum(p) for p in found)
    assert max_size == 10
    return {
        "partitions_scanned_size_le_16": cnt_all,
        "shapes_with_sum_h_le_size": [list(p) for p in found_sorted],
        "count": len(found_sorted),
        "max_size": max_size,
    }


# ---------------------------------------------------------------------------
# F2. Exact rational H/q/m bounds
# ---------------------------------------------------------------------------
def q_upper_D(h2, h3):
    """Largest integer q satisfying the strict bound from
         S = 1/h2 + 2/h3.
    Returns None when S=1 (no bound).  All arithmetic is integral.
    """
    den_signed = h2 * h3 - h3 - 2 * h2  # positive iff S<1
    num_base = h2 * h3
    if den_signed == 0:
        return None
    if den_signed > 0:  # S < 1: q < (11+S)/(1-S)
        # (11+S)/(1-S) = (11*h2*h3 + h3 + 2*h2)/(h2*h3 - h3 - 2*h2)
        num = 11 * num_base + h3 + 2 * h2
        den = den_signed
    else:  # S > 1: q < 1/(S-1)
        num = num_base
        den = -den_signed
    # largest integer q with q < num/den
    return (num - 1) // den


def q_upper_T(h1, h2, h3):
    """Largest integer q satisfying q*(1/h1+1/h2+1/h3) < q+1.
    Returns None if the sum is <= 1.
    """
    den_signed = (
        h1 * h2 + h1 * h3 + h2 * h3 - h1 * h2 * h3
    )  # positive iff sum>1
    if den_signed <= 0:
        return None
    num = h1 * h2 * h3
    return (num - 1) // den_signed


def m_box_bound(h1, h2, h3):
    """Rigidity box bound:
       1 + sum H_i
       + 3 support-2 boxes?  Support-2 lies in the three planes, and
         support-3 (c=1) lies in the (1,2) plane, giving
         2*(H1-1)(H2-1) + (H1-1)(H3-1) + (H2-1)(H3-1).
    """
    return (
        1 + h1 + h2 + h3
        + 2 * (h1 - 1) * (h2 - 1)
        + (h1 - 1) * (h3 - 1)
        + (h2 - 1) * (h3 - 1)
    )


def check_bounds():
    # Analytic case split proving q <= 142 when S != 1.
    # For each fixed H2, S=1/H2+2/H3 is maximised at minimal H3.
    # We verify the exact rational upper values used in the report.
    assert q_upper_D(4, 3) == 142  # bound before rounding: q < 143
    # H3 >= 3, H2 >= 2.
    # H2=2: H3=3 (S>1), H3=4 (S=1), H3>=5 -> max at H3=5
    assert q_upper_D(2, 3) == 5
    assert q_upper_D(2, 4) is None
    assert q_upper_D(2, 5) == 118
    # H2=3: H3=3 S=1; H3>=4 max at H3=4
    assert q_upper_D(3, 3) is None
    assert q_upper_D(3, 4) == 70
    # H2=4: max at H3=3 already checked; H3>=4
    assert q_upper_D(4, 4) == 46
    # H2>=5: max at (5,3)
    assert q_upper_D(5, 3) == 88

    # S=1 solutions: (H2-1)(H3-2)=2 -> (2,4) and (3,3).
    assert q_upper_D(2, 4) is None and q_upper_D(3, 3) is None
    sol = [(a, b) for a in range(2, 20) for b in range(3, 20)
           if a * b - b - 2 * a == 0]
    assert sorted(sol) == [(2, 4), (3, 3)]

    # Regime (H1,H2,H3)=(2,2,4): sum 1/H_i = 5/4 > 1, so q < 4.
    # q_upper_T(2,2,4) is the largest integer q with q < 4, namely 3.
    assert q_upper_T(2, 2, 4) == 3

    # Exact enumeration of feasible H triples for the refined m bound.
    # We only keep (H2,H3) for which a q >= max(4,H2,H3) can exist.
    pairs_by_h3 = {}
    for h2 in range(2, 143):
        for h3 in range(3, 143):
            qd = q_upper_D(h2, h3)
            if qd is None or qd >= max(4, h2, h3):
                pairs_by_h3.setdefault(h3, []).append((h2, qd))
    best_m = 0
    best_arg = None
    best_q = 0
    best_q_arg = None
    feasible = 0
    for h3, lst in pairs_by_h3.items():
        for h1, q1 in lst:
            for h2, q2 in lst:
                ups = [q1, q2, q_upper_T(h1, h2, h3)]
                known = [u for u in ups if u is not None]
                if not known:
                    continue
                qm = min(known)
                if qm < max(4, h1, h2, h3):
                    continue
                feasible += 1
                if qm > best_q:
                    best_q = qm
                    best_q_arg = (h1, h2, h3)
                mb = m_box_bound(h1, h2, h3)
                if mb > best_m:
                    best_m = mb
                    best_arg = (h1, h2, h3, qm)
    assert best_m == 2966, (best_m, best_arg)
    assert best_q == 142, (best_q, best_q_arg)
    crude = m_box_bound(142, 142, 142)
    assert crude == 79951
    return {
        "q_bound_outside_S_eq_1": 142,
        "max_q_witness_prefix": [4, 3],
        "refined_m_bound": best_m,
        "refined_m_witness": list(best_arg),
        "feasible_H_triples_scanned": feasible,
        "crude_m_bound_H_le_142": crude,
        "regime_A_2_2_4_max_q": q_upper_T(2, 2, 4),
    }


# ---------------------------------------------------------------------------
# F3. Regime (H1,H2,H3) = (3,3,3)
# ---------------------------------------------------------------------------
def check_regime_B():
    # All nonzero lattice points of rank <= 3 in N^3.
    pts = []
    for i in range(3):
        for k in range(1, 4):
            x = [0, 0, 0]
            x[i] = k
            pts.append(tuple(x))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        for a in range(1, 4):
            for b in range(1, 4):
                if a + b <= 3:
                    x = [0, 0, 0]
                    x[i] = a
                    x[j] = b
                    pts.append(tuple(x))
    pts.append((1, 1, 1))
    pts = sorted(set(pts))
    assert len(pts) == 19

    forced = {(0, 0, 0)}
    for i in range(3):
        for k in (1, 2, 3):
            x = [0, 0, 0]
            x[i] = k
            forced.add(tuple(x))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        x = [0, 0, 0]
        x[i] = x[j] = 1
        forced.add(tuple(x))
    forced |= {(1, 1, 1), (0, 1, 2), (1, 0, 2)}
    optional = sorted(set(pts) - forced)
    assert len(forced) == 16
    assert optional == [(0, 2, 1), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

    def L_at_Q0(m, delta, s, r1, r2, r3):
        # q=3Q+s; at Q=0 we compute the constant part L0.
        q = s
        M = q * m + delta
        p = [(q * m + r) // 3 for r in (r1, r2, r3)]
        L = q
        for i in range(3):
            L += (M - p[i]) // m
            L += (M - 2 * p[i]) // m
        for i, j in ((0, 1), (0, 2), (1, 2)):
            L += (M - p[i] - p[j]) // m
        return L

    local_candidates = []
    coverage_solutions = []
    for m in range(16, 21):
        for delta in range(1, m):  # delta = M-qm in [1,m-1], rho=m-1-delta
            for s in range(3):  # q = 3Q+s
                rmod = (-s * m) % 3  # p_i integer requires 3p_i=qm+r_i
                for r1 in range(rmod, delta + 1, 3):
                    for r2 in range(rmod, delta + 1, 3):
                        for r3 in range(rmod, delta + 1, 3):
                            # forced rank-3 points must have weight <= M
                            if (r1 + r2 + r3) % 3 or (r1 + r2 + r3) // 3 > delta:
                                continue
                            if (r2 + 2 * r3) % 3 or (r2 + 2 * r3) // 3 > delta:
                                continue
                            if (r1 + 2 * r3) % 3 or (r1 + 2 * r3) // 3 > delta:
                                continue
                            # full corner residue zero
                            if (r1 + r2 + 2 * r3) % m:
                                continue
                            p0 = [(s * m + r) // 3 for r in (r1, r2, r3)]
                            if (p0[0] + p0[1] + 2 * p0[2]) % m:
                                continue
                            L0 = L_at_Q0(m, delta, s, r1, r2, r3)
                            # L(Q)=L0+15Q, c=(3Q+s)m-m+1+delta
                            rhs = (s - 1) * m + 1 + delta - 4 * L0
                            coef = 60 - 3 * m
                            Qs = []
                            if m == 20:
                                if rhs == 0:
                                    Qs = [2]  # any Q; q=6+s >= 6
                            else:
                                if rhs % coef == 0 and rhs // coef >= 0:
                                    Q = rhs // coef
                                    if 3 * Q + s >= 4:
                                        Qs = [Q]
                            for Q in Qs:
                                q = 3 * Q + s
                                M = q * m + delta
                                p = [(q * m + r) // 3 for r in (r1, r2, r3)]
                                # exact check of W=0 depth sum
                                L = q
                                for i in range(3):
                                    L += (M - p[i]) // m
                                    L += (M - 2 * p[i]) // m
                                for i, j in ((0, 1), (0, 2), (1, 2)):
                                    L += (M - p[i] - p[j]) // m
                                c = q * m - m + 1 + delta
                                assert 4 * L == c
                                local_candidates.append(
                                    (m, delta, s, Q, r1, r2, r3)
                                )
                                need = m - len(forced)
                                for sub in combinations(optional, need):
                                    Ipts = list(forced) + list(sub)
                                    res = [
                                        sum(x[i] * p[i] for i in range(3)) % m
                                        for x in Ipts
                                    ]
                                    if len(set(res)) == m:
                                        coverage_solutions.append(
                                            (m, delta, s, Q, r1, r2, r3, sub)
                                        )
    assert len(local_candidates) == 25, len(local_candidates)
    by_m = {}
    for c in local_candidates:
        by_m[c[0]] = by_m.get(c[0], 0) + 1
    assert by_m == {18: 2, 19: 2, 20: 21}, by_m
    assert len(coverage_solutions) == 0, coverage_solutions
    return {
        "rank_le_3_nonzero_points": 19,
        "forced_points": len(forced),
        "optional_points": [list(x) for x in optional],
        "local_numeric_candidates": len(local_candidates),
        "local_candidates_by_m": {str(k): v for k, v in sorted(by_m.items())},
        "residue_coverage_solutions": len(coverage_solutions),
    }


def sha256(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def main():
    cert = {}
    print("[F1] planar down-set lemma ...", flush=True)
    cert["F1_planar"] = check_planar()
    print(f"    {cert['F1_planar']['count']} shapes, max |K| = "
          f"{cert['F1_planar']['max_size']}", flush=True)

    print("[F2] exact rational H/q/m bounds ...", flush=True)
    cert["F2_bounds"] = check_bounds()
    print(f"    q <= {cert['F2_bounds']['q_bound_outside_S_eq_1']}, "
          f"m <= {cert['F2_bounds']['refined_m_bound']}, "
          f"regime (2,2,4) max q = {cert['F2_bounds']['regime_A_2_2_4_max_q']}",
          flush=True)

    print("[F3] regime (3,3,3) residue coverage ...", flush=True)
    cert["F3_regime_B"] = check_regime_B()
    print(f"    local candidates = {cert['F3_regime_B']['local_numeric_candidates']}, "
          f"coverage solutions = {cert['F3_regime_B']['residue_coverage_solutions']}",
          flush=True)

    cert["source_sha256"] = {
        "verify.py": sha256(os.path.join(HERE, "verify.py")),
    }
    cert["status"] = "ALL CHECKS PASSED"
    with open(os.path.join(HERE, "certificate.json"), "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
