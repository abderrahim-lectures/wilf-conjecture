#!/usr/bin/env python3
"""
Exact verifier for m6 (swarm smxyo5fti, direction d5):
dominant-part doubling lemma and strict target positivity for
u = Delta - (q-1) >= 5, q >= 2u+2.

All arithmetic is Python integer arithmetic. No floating point is used.
Run: python3 verify.py
Writes certificate.json and prints ALL CHECKS PASSED.
"""
import json
import os
from itertools import combinations

# ---------------------------------------------------------------------------
# Basic exact helpers
# ---------------------------------------------------------------------------

def partitions(n, max_part=None):
    """All partitions of n as nonincreasing tuples."""
    if n == 0:
        yield ()
        return
    if max_part is None or max_part > n:
        max_part = n
    for first in range(max_part, 0, -1):
        for rest in partitions(n - first, min(first, n - first)):
            yield (first,) + rest


def n_t_count(lam, t):
    h = len(lam)
    return sum(1 for i in range(h) for j in range(i, h)
               if lam[i] + lam[j] >= t)


def valid_kunz(k):
    """Kunz inequalities for k_1,...,k_{m-1} (all k_r >= 1)."""
    m = len(k) + 1
    for i in range(1, m):
        ki = k[i - 1]
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            if ki + k[j - 1] + (i + j) // m < k[r - 1]:
                return False
    return True


def invariants_from_kunz(k):
    """Compute all invariants from the Kunz vector, from the definitions."""
    m = len(k) + 1
    w = [0] + [r + m * k[r - 1] for r in range(1, m)]
    c = max(w) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c

    # Primitive nonzero Apery elements: not a sum of two nonzero Apery elements.
    prim_nonzero = []
    witness_pairs = {r: [] for r in range(1, m)}
    for r in range(1, m):
        wr = w[r]
        pairs = []
        for i in range(1, m):
            for j in range(i, m):
                if w[i] + w[j] == wr:
                    pairs.append((i, j))
        witness_pairs[r] = pairs
        if not pairs:
            prim_nonzero.append(wr)
    primitives = [m] + prim_nonzero
    e = len(primitives)
    s = m - e

    # |L|, L = S cap [0,c): residue 0 contributes 0,m,..., plus residue chains.
    ell = 1 + (c - 1) // m
    for r in range(1, m):
        if w[r] < c:
            ell += (c - 1 - w[r]) // m + 1

    n = sum(1 for x in primitives if x < c)
    pq = sum(1 for x in primitives if x >= c)

    # Deficit vector d_r = b_r - k_r.
    d = [0] * m  # indexed by residue 1..m-1
    for r in range(1, m):
        br = q if r <= m - 1 - rho else q - 1
        d[r] = br - k[r - 1]
    Delta = sum(d[1:])

    # Decomposability breakdown.
    T = 0
    alpha_q = 0
    h = 0
    for r in range(1, m):
        if d[r] > 0:
            h += 1
            if witness_pairs[r]:
                T += 1
        else:
            if witness_pairs[r]:
                alpha_q += 1

    W0 = n * ell - q * (m - pq) + rho
    W = e * ell - c

    return {
        "m": m, "c": c, "q": q, "rho": rho, "w": w,
        "d": d, "Delta": Delta, "ell": ell,
        "e": e, "s": s, "n": n, "pq": pq,
        "T": T, "alpha_q": alpha_q, "h": h,
        "W0": W0, "W": W, "witness_pairs": witness_pairs,
    }


# ---------------------------------------------------------------------------
# 1. Exact small Kunz-box audit and strict-parent / theorem checks
# ---------------------------------------------------------------------------

def enumerate_valid_kunz(m, K):
    """All Kunz vectors of length m-1 with entries in 1..K."""
    k = [0] * (m - 1)
    def rec(pos):
        if pos == m - 1:
            kk = tuple(k)
            if valid_kunz(kk):
                yield kk
            return
        for v in range(1, K + 1):
            k[pos] = v
            # partial pruning for pairs among assigned coordinates
            rnew = pos + 1
            ok = True
            for i in range(1, rnew):
                s = (i + rnew) % m
                if s == 0 or s > rnew:
                    continue
                carry = (i + rnew) // m
                # k_i + k_r + carry >= k_s when both involved are assigned
                if s == rnew:
                    if k[i - 1] + v + carry < v:
                        ok = False
                        break
                else:
                    if k[i - 1] + v + carry < k[s - 1]:
                        ok = False
                        break
            # Also constraints where rnew serves as intermediate? deferred.
            if ok:
                yield from rec(pos + 1)
    yield from rec(0)


def check_boxes():
    rec = {"K": 12, "rows": {}, "strict_parent_failures": 0,
           "identity_failures": 0, "theorem_covered": 0,
           "theorem_violations": 0, "covered_s_gt_n": 0,
           "target_negative_all_rows_q_ge_2": 0,
           "target_equality_rows_q_ge_2": 0,
           "nonstandard_equality_rows_q_ge_2": 0}
    total_rows = 0
    for m in range(2, 7):
        rows = 0
        for k in enumerate_valid_kunz(m, 12):
            rows += 1
            inv = invariants_from_kunz(k)
            q = inv["q"]; rho = inv["rho"]; d = inv["d"]
            # Exact identities for q >= 2 (q=1 is the separate T_{m,1} convention).
            if q >= 2:
                if inv["Delta"] != inv["ell"] - q:
                    rec["identity_failures"] += 1
                if inv["s"] != inv["T"] + inv["alpha_q"]:
                    rec["identity_failures"] += 1
                if inv["n"] != 1 + inv["h"] - inv["T"]:
                    rec["identity_failures"] += 1
                if inv["m"] != 1 + inv["h"] + inv["pq"] + inv["alpha_q"]:
                    rec["identity_failures"] += 1
                if inv["W0"] + inv["pq"] != inv["n"] * inv["Delta"] - q * inv["s"] + rho + inv["pq"]:
                    rec["identity_failures"] += 1

            # Strict-parent lemma on every witness pair.
            Cset = {q, q + 1} if rho == 0 else {q - 1, q, q + 1}
            for r in range(1, m):
                for (i, j) in inv["witness_pairs"][r]:
                    if not (d[i] >= d[r] + 1 and d[j] >= d[r] + 1
                            and (d[i] + d[j] - d[r]) in Cset):
                        rec["strict_parent_failures"] += 1

            if q >= 2:
                slack = inv["W0"] + inv["pq"]
                if slack < 0:
                    rec["target_negative_all_rows_q_ge_2"] += 1
                elif slack == 0:
                    rec["target_equality_rows_q_ge_2"] += 1
                    if not (inv["n"] == 2 and inv["pq"] == 0):
                        rec["nonstandard_equality_rows_q_ge_2"] += 1

            # New theorem range.
            t = q - 1
            u = inv["Delta"] - t
            if inv["n"] >= 3 and u >= 5 and t >= 2 * u + 1:
                rec["theorem_covered"] += 1
                if inv["W0"] + inv["pq"] <= 0:
                    rec["theorem_violations"] += 1
                if inv["s"] > inv["n"]:
                    rec["covered_s_gt_n"] += 1
        rec["rows"][str(m)] = rows
        total_rows += rows
    rec["total_rows"] = total_rows
    assert rec["strict_parent_failures"] == 0
    assert rec["identity_failures"] == 0
    assert rec["theorem_violations"] == 0
    assert rec["covered_s_gt_n"] == 0
    assert rec["target_negative_all_rows_q_ge_2"] == 0
    assert rec["nonstandard_equality_rows_q_ge_2"] == 0
    return rec


# ---------------------------------------------------------------------------
# 2. Symbolic/arithmetic verification of the dominant-part lemma
# ---------------------------------------------------------------------------

def check_dominant_arithmetic():
    rec = {"u_max": 500, "min_u_d_minus_2": None,
           "all_strict": True, "cnt": 0}
    for u in range(5, 501):
        for d0 in range(0, u // 2 + 1):
            tmin = 2 * u + 1
            # t_min - 2d0 - 3 > u - d0
            if not (tmin - 2 * d0 - 3 > u - d0):
                rec["all_strict"] = False
            # lambda_1 = t_min - d0 > u + 3
            if not (tmin - d0 > u + 3):
                rec["all_strict"] = False
            val = u - d0 - 2
            if rec["min_u_d_minus_2"] is None or val < rec["min_u_d_minus_2"]:
                rec["min_u_d_minus_2"] = val
            rec["cnt"] += 1
    assert rec["all_strict"]
    assert rec["min_u_d_minus_2"] == 1  # u=5 or 6, d0=floor(u/2)

    # Counting algebra: n = |mu| + 2 - T, s = T + alpha;
    # 2T+alpha <= |mu| implies s <= n-2.
    alg = {"checked": 0, "failures": 0}
    for mu_len in range(0, 80):
        for T in range(0, mu_len + 1):
            for alpha in range(0, mu_len + 1):
                if 2 * T + alpha <= mu_len:
                    n = mu_len + 2 - T
                    s = T + alpha
                    alg["checked"] += 1
                    if not (s <= n - 2):
                        alg["failures"] += 1
    assert alg["failures"] == 0
    return {"dominance": rec, "counting_algebra": alg}


# ---------------------------------------------------------------------------
# 3. Independent partition consequence check
# ---------------------------------------------------------------------------

def check_partition_consequence():
    rec = {"u_checked": [], "partitions": 0, "N_ge_4": 0,
           "lambda1_gt_u_plus_3": 0, "failures": 0}
    for u in range(5, 9):
        rec["u_checked"].append(u)
        for t in (2 * u + 1, 2 * u + 2):
            for lam in partitions(t + u, t):
                rec["partitions"] += 1
                if n_t_count(lam, t) >= 4:
                    rec["N_ge_4"] += 1
                    if lam[0] > u + 3:
                        rec["lambda1_gt_u_plus_3"] += 1
                    else:
                        rec["failures"] += 1
    assert rec["failures"] == 0
    return rec


# ---------------------------------------------------------------------------
# 4. Verify the two u=8 exceptional profiles are excluded by the counting bound
# ---------------------------------------------------------------------------

def check_u8_exceptions():
    # From prior m6 report: the only u=8 profiles with A>n are
    # (d,mu)=(1,(3,2,2,1,1)) and (1,(2,2,2,1,1,1)) in rho>0.
    cases = [
        {"d": 1, "mu": [3, 2, 2, 1, 1], "h": 6, "T": 3, "n": 4, "A": 5, "s_eq_min": 5, "alpha_needed": 2},
        {"d": 1, "mu": [2, 2, 2, 1, 1, 1], "h": 7, "T": 3, "n": 5, "A": 6, "s_eq_min": 6, "alpha_needed": 3},
    ]
    out = []
    for c in cases:
        mu_len = len(c["mu"])
        assert mu_len == c["h"] - 1
        assert c["n"] == mu_len + 2 - c["T"]
        assert c["alpha_needed"] == c["A"] - c["T"]
        lhs = 2 * c["T"] + c["alpha_needed"]
        out.append({"mu_len": mu_len, "2T+alpha": lhs,
                    "violates_2T_plus_alpha_le_mu": lhs > mu_len})
        assert lhs > mu_len
    return out


def main():
    cert = {
        "swarm": "smxyo5fti",
        "member": "m6",
        "direction": "d5",
        "arithmetic": "exact Python integers only; no floating point",
    }

    box = check_boxes()
    cert["kunz_box_audit"] = box
    print("[1] Kunz box audit: rows=%d covered=%d strict_parent_fail=%d theorem_viol=%d"
          % (box["total_rows"], box["theorem_covered"],
             box["strict_parent_failures"], box["theorem_violations"]))

    dom = check_dominant_arithmetic()
    cert["dominant_part_arithmetic"] = dom
    print("[2] Dominant-part arithmetic: pairs=%d all_strict=%s counting_checks=%d"
          % (dom["dominance"]["cnt"], dom["dominance"]["all_strict"],
             dom["counting_algebra"]["checked"]))

    part = check_partition_consequence()
    cert["partition_consequence"] = part
    print("[3] Partition consequence: u=%s partitions=%d N>=4=%d failures=%d"
          % (part["u_checked"], part["partitions"], part["N_ge_4"],
             part["failures"]))

    exc = check_u8_exceptions()
    cert["u8_exceptional_profiles"] = exc
    print("[4] u=8 exceptional profiles: %s"
          % ["2T+alpha=%d>|mu|=%d" % (e["2T+alpha"], e["mu_len"]) for e in exc])

    cert["all_checks_passed"] = True
    with open("certificate.json", "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write("\n")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
