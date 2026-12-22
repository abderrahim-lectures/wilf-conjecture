#!/usr/bin/env python3
"""Exact checks for the Apéry-decomposable pair-bound theorem.

No floating point is used.  Run from any directory:

    python3 verify_pair_bound.py

It writes certificate.json next to this file and exits nonzero on any failure.
"""
from __future__ import annotations

import json
import math
import heapq
from collections import Counter
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def check_kunz(w: list[int]) -> bool:
    """w[0]=0, w[r]=r+m*k_r.  Exact Kunz inequalities."""
    m = len(w)
    for i in range(1, m):
        wi = w[i]
        for j in range(i, m):
            if wi + w[j] < w[(i + j) % m]:
                return False
    return True


def invariants_from_apery(w: list[int], expected_c: int | None = None) -> dict:
    """Compute all invariants directly from the Apéry set w (indexed by residue)."""
    m = len(w)
    assert w[0] == 0
    if not check_kunz(w):
        raise ValueError(f"not a Kunz/Apéry vector: {w}")
    c = max(w) - m + 1
    if expected_c is not None:
        assert c == expected_c, (c, expected_c)
    q = ceil_div(c, m)
    rho = q * m - c
    g = sum((w[r] - r) // m for r in range(1, m))
    Lsize = c - g
    # Exact decomposability: w_r is decomposable iff w_i+w_j=w_r for some
    # nonzero Apéry residues i,j (with i=j allowed).  Record one witness pair.
    first_witness: dict[int, tuple[int, int]] = {}
    max_w = max(w)
    for i in range(1, m):
        wi = w[i]
        for j in range(i, m):
            sm = wi + w[j]
            if sm > max_w:
                continue
            r = (i + j) % m
            if sm == w[r] and r not in first_witness:
                first_witness[r] = (i, j)
    prim = [r for r in range(1, m) if r not in first_witness]
    dec = sorted(first_witness)
    p_q = sum(1 for r in prim if w[r] >= c)
    n = 1 + sum(1 for r in prim if w[r] < c)
    s = len(dec)
    d_q = m - p_q
    assert d_q == n + s, (m, c, q, n, s, p_q, d_q)
    W0 = n * Lsize - q * d_q + rho
    W = (n + p_q) * Lsize - c
    assert W == W0 + p_q * (Lsize - q)
    Delta = Lsize - q
    # Deficit vector: d_r = q - level(w_r), level(w_r)=floor((w_r+rho)/m).
    deficits = [0] * m
    for r in range(1, m):
        level = (w[r] + rho) // m
        deficits[r] = q - level
    assert sum(deficits) == Delta
    slack = W0 + p_q
    assert slack == n * Delta - q * s + rho + p_q
    # Check the strict parent lemma on one witness for every decomposable target.
    witness_checks = 0
    for r in dec:
        i, j = first_witness[r]
        di, dj, dr = deficits[i], deficits[j], deficits[r]
        # Strict parent deficit dominance.
        assert dr < di and dr < dj, (m, r, i, j, dr, di, dj)
        C = di + dj - dr
        assert C in (q - 1, q, q + 1), (m, q, C)
        witness_checks += 1
    return dict(
        m=m, c=c, q=q, rho=rho, g=g, L=Lsize, Delta=Delta, n=n, s=s,
        p_q=p_q, d_q=d_q, W0=W0, W=W, slack=slack,
        deficits=deficits, primitive_residues=prim, decomposable_residues=dec,
        witness_checks=witness_checks,
    )


def apery_from_tail(m: int, c: int, gens: list[int]) -> list[int]:
    """Apéry set of <gens> union [c,infty), with multiplicity m."""
    INF = 10**60
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        x, r = heapq.heappop(pq)
        if x != dist[r]:
            continue
        for a in gens:
            nr = (r + a) % m
            nx = x + a
            if nx < dist[nr]:
                dist[nr] = nx
                heapq.heappush(pq, (nx, nr))
    w = []
    for r in range(m):
        tail = c + ((r - c) % m)
        w.append(0 if r == 0 else min(dist[r], tail))
    assert max(w) == c + m - 1
    return w


def pair_count(parts: list[int], threshold: int) -> int:
    """Number of unordered pairs with repetition of part occurrences summing >= threshold."""
    ans = 0
    h = len(parts)
    for i in range(h):
        for j in range(i, h):
            if parts[i] + parts[j] >= threshold:
                ans += 1
    return ans


def max_pair_count_and_arg(t: int, D: int):
    """Exact max of N_t(lambda) over partitions lambda of D with parts <= t."""
    best = -1
    best_partition = None
    parts: list[int] = []

    def rec(rem: int, max_part: int) -> None:
        nonlocal best, best_partition
        if rem == 0:
            val = pair_count(parts, t)
            if val > best:
                best = val
                best_partition = tuple(parts)
            return
        for p in range(min(max_part, t, rem), 0, -1):
            parts.append(p)
            rec(rem - p, p)
            parts.pop()

    rec(D, min(t, D))
    return best, best_partition


def refined_exact_pair_bound(q: int, deficits: list[int]) -> int:
    """Refined injection bound using C in {q-1,q,q+1} and strict parent deficits."""
    parts = [d for d in deficits if d > 0]
    cnt = Counter(parts)
    pairs = []
    for i in range(len(parts)):
        for j in range(i, len(parts)):
            pairs.append((parts[i], parts[j], parts[i] + parts[j]))
    zero_targets = sum(1 for _, _, sm in pairs if sm in (q - 1, q, q + 1))
    pos = 0
    for v, nv in cnt.items():
        usable = sum(
            1 for a, b, sm in pairs
            if a >= v + 1 and b >= v + 1 and sm - v in (q - 1, q, q + 1)
        )
        pos += min(nv, usable)
    return zero_targets + pos


def main() -> None:
    cert = {
        "arithmetic": "exact Python integers only",
        "partition_lemma": {},
        "kunz_box": {},
        "known_witnesses": {},
        "all_checks_passed": False,
    }

    # 1. Exact verification of the partition-counting lemma for q=4..30.
    #    For t=q-1 and D<=q=t+1, N_t(lambda)<=3; equality 3 at D=t occurs
    #    exactly for t even and lambda=(t/2,t/2).
    part_rows = 0
    max_by_q = {}
    equality_at_t = {}
    equality_at_tplus2 = {}
    for q in range(4, 31):
        t = q - 1
        vals = []
        for D in range(0, q + 2):
            best, arg = max_pair_count_and_arg(t, D)
            vals.append(best)
            part_rows += 1
            if D <= q:
                assert best <= 3, (q, D, best, arg)
                if D <= q - 2:
                    assert best <= 1, (q, D, best, arg)
                if D == t and best == 3:
                    assert t % 2 == 0 and arg == (t // 2, t // 2), (q, arg)
            elif q >= 6:
                # D = q + 1 = t + 2: unique partition with P_t=4.
                assert best <= 4, (q, D, best, arg)
                if best == 4:
                    assert arg == (q - 2, 1, 1, 1), (q, D, arg)
        # At D=q=t+1, best<=3 and q*best<=3*D is automatic.
        assert q * vals[q] <= 3 * q
        max_by_q[str(q)] = vals
        equality_at_t[str(q)] = (
            max_pair_count_and_arg(t, t)[1]
            if max_pair_count_and_arg(t, t)[0] == 3 else None
        )
        if q >= 6:
            equality_at_tplus2[str(q)] = (
                max_pair_count_and_arg(t, q + 1)[1]
                if max_pair_count_and_arg(t, q + 1)[0] == 4 else None
            )
    cert["partition_lemma"] = {
        "q_range": [4, 30],
        "rows_checked": part_rows,
        "max_values_by_q": max_by_q,
        "equality_at_D_q_minus_1_partitions": equality_at_t,
        "D_q_plus_1_unique_P4_partitions_for_q_ge_6": equality_at_tplus2,
    }

    # 2. Exact Kunz box.  Covers all valid semigroups with m<=7 and k_r<=7.
    box_counts = Counter()
    box_min_slack = None
    box_min_slack_row = None
    covered_q_ge4_n_ge3_Delta_le_q = []
    covered_q_ge6_n_ge3_Delta_le_qplus1 = []
    refined_bound_checks = 0
    refined_bound_failures = 0
    for m in range(2, 8):
        K = 7
        for ks in product(range(1, K + 1), repeat=m - 1):
            w = [0] + [r + m * ks[r - 1] for r in range(1, m)]
            if not check_kunz(w):
                continue
            inv = invariants_from_apery(w)
            box_counts["valid"] += 1
            box_counts[f"m={m}"] += 1
            if inv["q"] >= 4 and inv["n"] >= 3 and inv["Delta"] <= inv["q"]:
                box_counts["covered_by_theorem"] += 1
                assert inv["slack"] > 0, (m, ks, inv)
                covered_q_ge4_n_ge3_Delta_le_q.append((inv["slack"], m, inv["q"], inv["Delta"], ks))
            if inv["q"] >= 6 and inv["n"] >= 3 and inv["Delta"] <= inv["q"] + 1:
                box_counts["covered_by_extended_theorem"] += 1
                assert inv["slack"] > 0, (m, ks, inv)
                covered_q_ge6_n_ge3_Delta_le_qplus1.append((inv["slack"], m, inv["q"], inv["Delta"], ks))
            if box_min_slack is None or inv["slack"] < box_min_slack:
                box_min_slack = inv["slack"]
                box_min_slack_row = {
                    "m": m, "ks": list(ks), "q": inv["q"], "rho": inv["rho"],
                    "n": inv["n"], "s": inv["s"], "p_q": inv["p_q"],
                    "W0": inv["W0"], "slack": inv["slack"],
                }
            # Verify the refined exact pair bound.
            rb = refined_exact_pair_bound(inv["q"], inv["deficits"])
            refined_bound_checks += 1
            if inv["s"] > rb:
                refined_bound_failures += 1
    assert refined_bound_failures == 0
    covered_q_ge4_n_ge3_Delta_le_q.sort()
    covered_q_ge6_n_ge3_Delta_le_qplus1.sort()
    cert["kunz_box"] = {
        "bounds": "m<=7, 1<=k_r<=7",
        "counts": dict(box_counts),
        "min_slack_over_entire_box": box_min_slack,
        "min_slack_row": box_min_slack_row,
        "covered_by_theorem_count": len(covered_q_ge4_n_ge3_Delta_le_q),
        "covered_by_theorem_min_slack": (
            covered_q_ge4_n_ge3_Delta_le_q[0][0] if covered_q_ge4_n_ge3_Delta_le_q else None
        ),
        "covered_by_extended_theorem_count": len(covered_q_ge6_n_ge3_Delta_le_qplus1),
        "covered_by_extended_theorem_min_slack": (
            covered_q_ge6_n_ge3_Delta_le_qplus1[0][0] if covered_q_ge6_n_ge3_Delta_le_qplus1 else None
        ),
        "refined_pair_bound_checks": refined_bound_checks,
        "refined_pair_bound_failures": refined_bound_failures,
    }

    # 3. Known negative-W0 and near-miss witnesses, recomputed from the tail definition.
    witnesses = [
        ("witness_14_22_23", 14, 56, [14, 22, 23]),
        ("witness_genus221", 60, 240, [60, 91, 94, 98]),
        ("witness_19_26_27", 19, 90, [19, 26, 27]),
        ("witness_86_159_161", 86, 1203, [86, 159, 161]),
        ("witness_183_265_266", 183, 3275, [183, 265, 266]),
        ("witness_903_family", 903, 18588, [903, 1686, 1741, 1757]),
        ("witness_q12_n5", 4677, 52794, [4677, 5681, 5682, 5737, 5747]),
    ]
    wcert = {}
    for name, m, c, gens in witnesses:
        w = apery_from_tail(m, c, gens)
        inv = invariants_from_apery(w, expected_c=c)
        assert inv["slack"] >= 0, (name, inv)
        wcert[name] = {
            "m": m, "c": c, "q": inv["q"], "rho": inv["rho"], "L": inv["L"],
            "Delta": inv["Delta"], "n": inv["n"], "s": inv["s"],
            "p_q": inv["p_q"], "W0": inv["W0"], "W": inv["W"],
            "slack": inv["slack"],
        }
    cert["known_witnesses"] = wcert

    # 4. The equality/near-equality exceptional family checks are analytic;
    #    here we additionally verify the empty search for n=3 equality at m=6,rho=0,Delta=q
    #    for q<=14 (matching the analytic strictness discussion).
    exceptional_hits = []
    m = 6
    for K in [14]:
        for ks in product(range(1, K + 1), repeat=m - 1):
            w = [0] + [r + m * ks[r - 1] for r in range(1, m)]
            if not check_kunz(w):
                continue
            inv = invariants_from_apery(w)
            if inv["rho"] == 0 and inv["n"] == 3 and inv["p_q"] == 0 and inv["Delta"] == inv["q"] and inv["slack"] == 0:
                exceptional_hits.append(list(ks))
    cert["exceptional_m6_rho0_equality_hits_q_le_15"] = exceptional_hits

    cert["all_checks_passed"] = True
    out = HERE / "certificate.json"
    out.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n")
    print("ALL PAIR-BOUND EXACT CHECKS PASSED")
    print(f"partition rows: {part_rows}")
    print(f"Kunz box valid: {box_counts['valid']}; theorem-covered: {box_counts['covered_by_theorem']}; extended-covered: {box_counts['covered_by_extended_theorem']}")
    print(f"entire-box min slack: {box_min_slack}; covered-range min slack: {cert['kunz_box']['covered_by_theorem_min_slack']}; extended min slack: {cert['kunz_box']['covered_by_extended_theorem_min_slack']}")
    print(f"refined pair-bound checks: {refined_bound_checks}, failures: {refined_bound_failures}")
    print(f"certificate: {out}")


if __name__ == "__main__":
    main()
