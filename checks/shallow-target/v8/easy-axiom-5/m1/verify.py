#!/usr/bin/env python3
"""Exact verifier for member m1 (swarm smxyoavkc, Easy-axiom V).

All assertions use exact Python integers or fractions.Fraction; no floating point.
Run from this directory:  python3 verify.py
Writes m1_certificate.json and prints ALL CHECKS PASSED on success.
"""
import json
import os
import sys
from fractions import Fraction

# ---------------------------------------------------------------------------
# Basic exact Kunz machinery (self-contained)
# ---------------------------------------------------------------------------

def valid_kunz(k):
    """Full Kunz validity check for tuple k with k[0]=0, k[r]>=1."""
    m = len(k)
    if k[0] != 0 or any(k[r] < 1 for r in range(1, m)):
        return False
    for a in range(1, m):
        for b in range(a, m):
            r = (a + b) % m
            if r == 0:
                continue
            eps = 1 if a + b >= m else 0
            if k[r] > k[a] + k[b] + eps:
                return False
    return True


def semigroup_stats(k):
    """Exact invariants of the numerical semigroup defined by Kunz vector k."""
    k = tuple(k)
    m = len(k)
    assert valid_kunz(k), ("invalid Kunz vector", k)
    q = max(k[1:])
    w = [0] + [k[r] * m + r for r in range(1, m)]
    maxw = max(w)
    c = maxw - m + 1
    rho = q * m - c
    # nonzero Apéry residues decomposable as sum of two nonzero Apéry elements
    dec = [False] * m
    for a in range(1, m):
        for b in range(a, m):
            val = w[a] + w[b]
            r = val % m
            if r != 0 and val == w[r]:
                dec[r] = True
    s = sum(1 for r in range(1, m) if dec[r])
    e = m - s
    P = sorted([m] + [w[r] for r in range(1, m) if not dec[r]])
    assert len(P) == e
    g = sum(k[1:])
    ell = c - g
    # direct |S cap [0,c)| check
    ell_direct = sum(1 for x in range(c) if x == 0 or x % m == 0 or x >= w[x % m])
    # note x % m == 0 handled by w[0]=0 <= x
    ell_direct = sum(1 for x in range(c) if x == 0 or x >= w[x % m])
    assert ell == ell_direct
    D = sum(q - k[r] for r in range(1, m))
    W = e * ell - c
    W0 = None  # not needed for node-1 assertions
    # exact identities from results/easy-axiom-4.md
    assert rho == (q * m - c) and 0 <= rho <= m - 2
    assert D == ell - q + rho
    assert W == e * D - s * q - (e - 1) * rho
    assert W == e * (ell - q) - s * q + rho
    # conductor sanity: c-1 not in S, c in S (by construction of maxw)
    assert w[(c - 1) % m] > c - 1
    assert c >= w[c % m]
    return dict(m=m, k=k, w=w, c=c, q=q, rho=rho, e=e, s=s, P=P,
                g=g, ell=ell, D=D, W=W, dec=dec)


def enum_kunz(m, Q):
    """All valid Kunz vectors of length m with max k_r <= Q."""
    k = [0] * m

    def bt(t):
        if t == m:
            yield tuple(k)
            return
        for val in range(1, Q + 1):
            k[t] = val
            ok = True
            for a in range(1, t):
                b = (t - a) % m
                if b == 0 or b >= t:
                    continue
                eps = 1 if a + b >= m else 0
                if k[t] > k[a] + k[b] + eps:
                    ok = False
                    break
            if not ok:
                continue
            for b in range(1, t + 1):
                r = (t + b) % m
                if r == 0 or r >= t:
                    continue
                eps = 1 if t + b >= m else 0
                if k[r] > k[t] + k[b] + eps:
                    ok = False
                    break
            if not ok:
                continue
            yield from bt(t + 1)
        k[t] = 0

    yield from bt(1)


# ---------------------------------------------------------------------------
# The refined LP bound
# ---------------------------------------------------------------------------

def A_bound(D, q):
    return Fraction(2 * D * D, q * q) + Fraction(D, q)


def B_bound(D, q):
    return Fraction((2 * D + 1) ** 2, 16 * q - 24)


def O_bound(D, q):
    """Easy-axiom IV m4 bound (2D+1)^2 / (8(q-1))."""
    return Fraction((2 * D + 1) ** 2, 8 * (q - 1))


def lp_bound_holds(D, q, s):
    """Exact integer check of s <= max{A(D,q), B(D,q)}."""
    if q < 4:
        return True
    return (2 * D * D + D * q >= s * q * q) or \
           ((2 * D + 1) ** 2 >= 8 * s * (2 * q - 3))


def clean_AB_criterion(e, s, q):
    """Clean two-inequality sufficient condition of Corollary 2.3."""
    return (e * (e - 1) >= 2 * s) and \
           ((2 * s * q + e - 2) ** 2 < s * e * e * (16 * q - 24))


def strict_AB_criterion(e, s, q):
    """Clean two-inequality strict condition of Corollary 2.5."""
    return (e * (e - 1) > 2 * s) and \
           ((2 * s * q + e) ** 2 < s * e * e * (16 * q - 24))


# ---------------------------------------------------------------------------
# Finite exact checks
# ---------------------------------------------------------------------------

def check_algebra_grid():
    """Exact rational grid checks for algebraic assertions in the report."""
    rows = 0
    equality_locations = []
    for q in range(4, 61):
        for D in range(1, 201):
            A = A_bound(D, q)
            B = B_bound(D, q)
            O = O_bound(D, q)
            assert A <= O, (q, D, A, O)
            assert B < O, (q, D, B, O)
            # O - A = (2D(q-2)-q)^2 / (8(q-1)q^2)
            diff_num = (2 * D * (q - 2) - q) ** 2
            diff_den = 8 * (q - 1) * q * q
            assert O - A == Fraction(diff_num, diff_den)
            if A == O:
                equality_locations.append((q, D))
            # B/O = (q-1)/(2q-3)
            assert B == O * Fraction(q - 1, 2 * q - 3)
            if D >= 2:
                assert A < O and B < O
            if q in (4, 5, 6):
                assert A > B, (q, D, A, B)
            rows += 1
    # equality A=O only at D=q/(2(q-2)): integer only q=4,D=1 in range
    assert equality_locations == [(4, 1)], equality_locations
    return {"rows": rows,
            "A_le_O": True,
            "B_lt_O": True,
            "A_gt_B_for_q_4_5_6_D_ge_1": True,
            "A_lt_O_and_B_lt_O_for_D_ge_2": True,
            "AO_equality_rows": equality_locations}


def pair_count_from_counts(counts, q):
    """Number of unordered pairs (loops allowed) with weights sum >= q."""
    P = 0
    for a in range(q):
        ca = counts[a]
        if ca == 0:
            continue
        if 2 * a >= q:
            P += ca * (ca + 1) // 2
        for b in range(a + 1, q):
            if a + b >= q:
                P += ca * counts[b]
    return P


def check_weight_multiset_grid():
    """Check P <= max(A(D,q),B(D,q)) on all small weight multisets."""
    rows = 0
    tight = 0
    for q in range(4, 9):
        # all multisets of size <= 6 (extra zero weights appended conceptually)
        # generate counts with sum <= 6 by choosing exact N loops
        for N in range(1, 7):
            def recN(d, left, counts):
                nonlocal rows, tight
                if d == q - 1:
                    counts.append(left)
                    D = sum(i * counts[i] for i in range(q))
                    P = pair_count_from_counts(counts, q)
                    A = A_bound(D, q)
                    B = B_bound(D, q)
                    assert Fraction(P) <= max(A, B), (q, tuple(counts), D, P, A, B)
                    if Fraction(P) == max(A, B):
                        tight += 1
                    rows += 1
                    counts.pop()
                    return
                for c in range(left + 1):
                    counts.append(c)
                    recN(d + 1, left - c, counts)
                    counts.pop()
            recN(0, N, [])
    return {"q_range": [4, 8], "N_range": [1, 6],
            "multisets_checked": rows, "bound_tight_rows": tight}


def check_witness(m, k, label):
    """Recompute a witness semigroup exactly and record its invariants."""
    st = semigroup_stats(k)
    q, rho, e, s, D, ell, W, c = (st[q_] for q_ in
        ("q", "rho", "e", "s", "D", "ell", "W", "c"))
    slack = e * D - s * q
    assert slack == W + (e - 1) * rho
    assert lp_bound_holds(D, q, s)
    rec = {
        "label": label,
        "m": st["m"],
        "k": list(k),
        "w": st["w"],
        "P": st["P"],
        "c": c,
        "q": q,
        "rho": rho,
        "e": e,
        "s": s,
        "D_q": D,
        "ell": ell,
        "W": W,
        "slack": slack,
        "A_bound": str(A_bound(D, q)),
        "B_bound": str(B_bound(D, q)),
        "max_AB_bound": str(max(A_bound(D, q), B_bound(D, q))),
        "old_range_e2_ge_s_qm1": (e * e >= s * (q - 1)),
        "A_condition": (e * (e - 1) >= 2 * s),
        "A_strict_condition": (e * (e - 1) > 2 * s),
        "B_clean_condition": ((2 * s * q + e - 2) ** 2 < s * e * e * (16 * q - 24)),
        "residual_box": (e < s and e * e < s * (q - 1) and
                         8 * (q - 1) * s * e * e <= (2 * s * q + e - 2) ** 2)
    }
    return st, rec


def scan_kunz_boxes(boxes):
    """Exact scan of valid Kunz boxes; verifies identities, LP bound, new range."""
    summary = {
        "boxes": [list(b) for b in boxes],
        "rows": 0,
        "q_ge_4_s_ge_2_rows": 0,
        "old_range_rows": 0,
        "new_A_rows": 0,
        "new_Bclean_rows": 0,
        "new_AB_rows": 0,
        "new_not_old_rows": 0,
        "residual_box_rows": 0,
        "residual_new_AB_rows": 0,
        "new_not_old_witness_min": None,
        "minimum_slack_q4s2": None,
        "minimum_slack_row": None,
        "equality_rows": [],
        "violations_lp_bound": 0,
        "violations_node1_scan": 0,
        "violations_new_range": 0,
        "violations_strict_range": 0,
        "violations_residual_strict": 0,
        "violations_equality_restriction": 0,
    }
    min_slack = None
    min_row = None
    for (m, Q) in boxes:
        for k in enum_kunz(m, Q):
            summary["rows"] += 1
            st = semigroup_stats(k)
            q = st["q"]
            if q < 4:
                continue
            s = st["s"]
            e = st["e"]
            D = st["D"]
            # LP bound on every q>=4 row (holds for any s, loops included)
            if not lp_bound_holds(D, q, s):
                summary["violations_lp_bound"] += 1
            if s < 2:
                continue
            summary["q_ge_4_s_ge_2_rows"] += 1
            slack = e * D - s * q
            if slack < 0:
                summary["violations_node1_scan"] += 1
            oldr = (e * e >= s * (q - 1))
            Ar = (e * (e - 1) >= 2 * s)
            Br = ((2 * s * q + e - 2) ** 2 < s * e * e * (16 * q - 24))
            ABr = Ar and Br
            if oldr:
                summary["old_range_rows"] += 1
            if Ar:
                summary["new_A_rows"] += 1
            if Br:
                summary["new_Bclean_rows"] += 1
            if ABr:
                summary["new_AB_rows"] += 1
                if slack < 0:
                    summary["violations_new_range"] += 1
            if (not oldr) and (Ar or ABr):
                summary["new_not_old_rows"] += 1
            # strict range corollaries
            if q <= 6 and e * (e - 1) > 2 * s:
                if slack <= 0:
                    summary["violations_strict_range"] += 1
            if strict_AB_criterion(e, s, q):
                if slack <= 0:
                    summary["violations_strict_range"] += 1
            # residual box of Easy-axiom IV
            res = (e < s and e * e < s * (q - 1) and
                   8 * (q - 1) * s * e * e <= (2 * s * q + e - 2) ** 2)
            if res:
                summary["residual_box_rows"] += 1
                if ABr:
                    summary["residual_new_AB_rows"] += 1
                    if slack < 0:
                        summary["violations_new_range"] += 1
            # equality restrictions (Theorem 2.5)
            if slack == 0:
                ok_disj = (e * (e - 1) <= 2 * s) or \
                          ((2 * s * q + e) ** 2 >= s * e * e * (16 * q - 24))
                if not ok_disj:
                    summary["violations_equality_restriction"] += 1
                if len(summary["equality_rows"]) < 50:
                    summary["equality_rows"].append({
                        "m": m, "k": list(k), "q": q, "rho": st["rho"],
                        "e": e, "s": s, "D_q": D, "ell": st["ell"],
                        "W": st["W"], "slack": slack})
            if min_slack is None or slack < min_slack:
                min_slack = slack
                min_row = {"m": m, "k": list(k), "q": q, "rho": st["rho"],
                           "e": e, "s": s, "D_q": D, "slack": slack}
    summary["minimum_slack_q4s2"] = min_slack
    summary["minimum_slack_row"] = min_row
    for key in ("violations_lp_bound", "violations_node1_scan",
                "violations_new_range", "violations_strict_range",
                "violations_equality_restriction"):
        assert summary[key] == 0, (key, summary[key])
    return summary


def main():
    out = {}
    out["reproduction_command"] = "cd research/easy-axiom-5/m1 && python3 verify.py"

    # 1. Algebraic rational grid
    out["algebra_grid"] = check_algebra_grid()

    # 2. Weight-multiset grid for the LP bound
    out["weight_multiset_grid"] = check_weight_multiset_grid()

    # 3. Exact witnesses
    witnesses_specs = [
        # q=4 residual-box witness, equality in new A threshold e(e-1)=2s
        (10, (0, 1, 1, 2, 2, 2, 3, 3, 4, 4), "W0_q4_residual_newA_equality"),
        # q=6 new-not-old range witness (outside old e^2 >= s(q-1))
        (8, (0, 2, 2, 2, 4, 4, 4, 6), "W1_q6_new_not_old"),
        # q=7 new-not-old range witness, satisfies both clean inequalities
        (8, (0, 2, 2, 3, 4, 5, 6, 7), "W2_q7_new_not_old"),
    ]
    out["witnesses"] = []
    for m, k, label in witnesses_specs:
        st, rec = check_witness(m, k, label)
        out["witnesses"].append(rec)

    # hard assertions on named witnesses (all numbers listed in REPORT.md)
    w0, w1, w2 = out["witnesses"]
    assert w0["slack"] == 32 and w0["residual_box"] and w0["A_condition"]
    assert w0["m"] == 10 and w0["e"] == 4 and w0["s"] == 6 and w0["q"] == 4
    assert w0["c"] == 40 and w0["ell"] == 18 and w0["W"] == 32 and w0["D_q"] == 14
    assert w0["rho"] == 0 and not w0["old_range_e2_ge_s_qm1"]
    assert w0["e"] * (w0["e"] - 1) == 12 == 2 * w0["s"]
    assert w0["e"] * w0["e"] == 16 < 18 == w0["s"] * (w0["q"] - 1)
    assert 8 * 3 * 6 * 16 == 2304 <= 2500 == (2 * 6 * 4 + 4 - 2) ** 2
    assert w1["m"] == 8 and w1["q"] == 6 and w1["rho"] == 0
    assert w1["c"] == 48 and w1["ell"] == 24 and w1["W"] == 48
    assert w1["e"] == 4 and w1["s"] == 4 and w1["D_q"] == 18
    assert w1["A_condition"] and not w1["old_range_e2_ge_s_qm1"]
    assert w1["e"] * (w1["e"] - 1) == 12 >= 8 == 2 * w1["s"]
    assert w1["e"] ** 2 == 16 < 20 == w1["s"] * (w1["q"] - 1)
    assert w1["slack"] == 48
    assert w2["m"] == 8 and w2["q"] == 7 and w2["rho"] == 0
    assert w2["c"] == 56 and w2["ell"] == 27 and w2["W"] == 52
    assert w2["e"] == 4 and w2["s"] == 4 and w2["D_q"] == 20
    assert w2["A_condition"] and w2["B_clean_condition"]
    assert not w2["old_range_e2_ge_s_qm1"] and w2["slack"] == 52
    assert w2["e"] ** 2 == 16 < 24 == w2["s"] * (w2["q"] - 1)
    assert (2 * 4 * 7 + 4 - 2) ** 2 == 58 ** 2 == 3364
    assert 4 * 16 * (16 * 7 - 24) == 5632
    assert out["weight_multiset_grid"]["multisets_checked"] == 6310
    assert out["weight_multiset_grid"]["bound_tight_rows"] == 53

    # 4. Exhaustive Kunz boxes
    boxes = [(2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (7, 6), (8, 6),
             (9, 5), (10, 4), (11, 3)]
    out["kunz_boxes"] = scan_kunz_boxes(boxes)
    kb = out["kunz_boxes"]
    assert kb["rows"] == 211866
    assert kb["q_ge_4_s_ge_2_rows"] == 74240
    assert kb["old_range_rows"] == 73240
    assert kb["new_A_rows"] == 74094
    assert kb["new_not_old_rows"] == 854
    assert kb["residual_box_rows"] == 597
    assert kb["residual_new_AB_rows"] == 453
    assert kb["minimum_slack_q4s2"] == 0
    assert len(kb["equality_rows"]) == 4
    assert all(r["e"] == 2 and r["rho"] == 0 for r in kb["equality_rows"])

    out["all_checks_passed"] = True
    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             "m1_certificate.json")
    with open(cert_path, "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
    # deterministic digest of the certificate content (without itself)
    print("Certificate written to", cert_path)
    print("ALGEBRA GRID ROWS:", out["algebra_grid"]["rows"])
    print("WEIGHT MULTISET ROWS:", out["weight_multiset_grid"]["multisets_checked"])
    print("KUNZ BOX ROWS:", out["kunz_boxes"]["rows"],
          "q>=4,s>=2 rows:", out["kunz_boxes"]["q_ge_4_s_ge_2_rows"],
          "new_AB rows:", out["kunz_boxes"]["new_AB_rows"],
          "residual rows:", out["kunz_boxes"]["residual_box_rows"],
          "min slack:", out["kunz_boxes"]["minimum_slack_q4s2"])
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
