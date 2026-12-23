#!/usr/bin/env python3
"""
Exact verifier for the complete n>=5 classification of the Boolean
truncation-defect condition (BT), including the sporadic region q<T and
the small-n strip q>200.

Direction d6 (Boolean sporadic q<T for n>=5 and small-n strip q>200),
swarm smxzjkzvg, member m3.

All assertions use Python integers only (math.comb / int); no floating
point anywhere.  The analytic proof is in PROOF.md.  This script checks:
  1. the exact algebraic reductions used in the proof on a finite grid;
  2. the closed-form classification against the literal definition of
     (BT) for q=4..70 (all n=2..q+5) and q=201..260 (all n=2..q+5);
  3. the full 20,882-cell table q=4..200 (n=2..q+5) reconstructed from
     the accepted m3 certificate research/corrected-depth-4/audit_m3_boolean;
  4. threshold non-integrality / spacing / automatic-inequality lemmas on
     finite parameter ranges;
  5. counts, examples, and small-n strip q=201..300 samples.

Run: python3 verify_boolean_classification.py
Writes certificate.json and prints its SHA-256.
"""

from math import comb
from fractions import Fraction
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
M3_CERT = os.path.join(ROOT, "research", "corrected-depth-4",
                       "audit_m3_boolean", "certificate.json")

# ----------------------------------------------------------------------
# Literal definitions from results/corrected-depth-4.md section 6
# ----------------------------------------------------------------------

def B_k(q, n, k):
    return (q - k) * (n * n - comb(n + k - 1, k))


def Bfun(q, n):
    return min(B_k(q, n, k) for k in range(1, q + 1))


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def Delta(q, n):
    return Phi(q, n) - Bfun(q, n)


def Slack(q, n):
    return Delta(q, n) - Delta(q - 1, n)


def F_k(q, n, k):
    return (q * comb(n + k - 2, k)
            - (n - 1) * comb(n + k - 2, k - 1)
            - comb(n + q - 3, q - 1))


def maxF(q, n):
    return max(F_k(q, n, k) for k in range(2, q + 1))


def M_noB(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)


def direct_hold(q, n):
    """Literal (BT) from the definition (no reduction assumed)."""
    lhs = max(maxF(q, n), M_noB(q, n))
    rhs = Slack(q, n)
    return lhs <= rhs


# ----------------------------------------------------------------------
# Closed-form classification proved in PROOF.md
# ----------------------------------------------------------------------

def pred_hold(q, n):
    """
    Complete classification of (BT) for q>=4, n>=2, using the accepted
    n=2 (E.3) and n=3,4 (G.2) all-q failures plus the new n>=5 theorem.
    """
    if n <= 4:
        return False
    if n == 5:
        return q in (8, 12)
    # n >= 6
    m = n - 1
    if 5 <= q <= n - 1:              # a = 0, b = q-1 in [4, m-1]
        return True
    if q < n + 2:                    # q=4 or q in {n, n+1} gaps
        return False
    # q = a n + b + 1 with 1 <= a <= n-3, 1 <= b <= n-2-a
    for a in range(1, n - 2):
        b = q - 1 - n * a
        if b < 1:
            break
        if b <= n - 2 - a:
            return True
        if b > n:
            continue
    return False


def explicit_hold_description(n):
    """Human-readable description of the hold set for n>=5 (sanity helper)."""
    if n == 5:
        return "q in {8,12}"
    m = n - 1
    a0 = list(range(5, n))           # 5..n-1
    apos = [(a, b, a * n + b + 1)
            for a in range(1, n - 2)
            for b in range(1, n - 1 - a)]
    return {"a0_range": (5, n - 1), "a0_count": len(a0),
            "apos_count": len(apos), "apos": apos}


# ----------------------------------------------------------------------
# Exact sweep using precomputed c_k,d_k (literal formulas rewritten)
# ----------------------------------------------------------------------

def direct_sweep_for_n(n, qlo, qhi):
    """
    Exact (BT) check from the definitions for all q in [qlo,qhi], using
    c_k = C(n+k-1,k), d_k = C(n+k-2,k), and the literal formulas
      B_q = -max_k (q-k)(c_k-n^2),
      Delta_q = n^2 - c_{q-1} + max_k(q-k)(c_k-n^2),
      maxF = max_{2<=k<=q}(q-k)d_k - d_{q-1},
      M_noB = -n(n-1) - d_{q-1}.
    """
    N = n * n
    c = [0] * (qhi + 1)
    d = [0] * (qhi + 1)
    for k in range(1, qhi + 1):
        c[k] = comb(n + k - 1, k)
        d[k] = comb(n + k - 2, k)
    out = {}
    for q in range(qlo, qhi + 1):
        Wq = max((q - k) * (c[k] - N) for k in range(1, q + 1))
        Wqm = max((q - 1 - k) * (c[k] - N) for k in range(1, q))
        Mq = max((q - k) * d[k] for k in range(2, q + 1))
        Slack_q = Wq - Wqm - d[q - 1]
        maxF_q = Mq - d[q - 1]
        MnoB_q = -(n - 1) * n - d[q - 1]
        out[q] = max(maxF_q, MnoB_q) <= Slack_q
    return out


def main():
    cert = {"direction": "d6", "swarm": "smxzjkzvg", "member": "m3",
            "exact_arithmetic": "Python int only; no floating point",
            "checks": {}}
    def log(msg):
        print(msg, flush=True)

    # ------------------------------------------------------------------
    # 1. Algebraic reductions on a finite grid
    # ------------------------------------------------------------------
    log("[1] Checking algebraic reductions on q=4..40, n=2..30 ...")
    cell1 = 0
    for q in range(4, 41):
        for n in range(2, 31):
            N = n * n
            m = n - 1
            c = [0] + [comb(k + m, m) for k in range(1, q + 1)]
            d = [0] + [comb(k + m - 1, m - 1) for k in range(1, q + 1)]
            # B_q = -W(q)
            Wq = max((q - k) * (c[k] - N) for k in range(1, q + 1))
            assert -Bfun(q, n) == Wq
            # Phi and Slack
            assert Phi(q, n) == N - c[q - 1]
            Wqm = max((q - 1 - k) * (c[k] - N) for k in range(1, q))
            assert Slack(q, n) == Wq - Wqm - d[q - 1]
            # F identity
            for k in range(2, q + 1):
                assert F_k(q, n, k) == (q - k) * d[k] - d[q - 1]
            assert maxF(q, n) == max((q - k) * d[k]
                                     for k in range(2, q + 1)) - d[q - 1]
            assert M_noB(q, n) == -(n - 1) * n - d[q - 1]
            assert M_noB(q, n) < F_k(q, n, q)
            # (BT) equivalence
            Mq = max((q - k) * d[k] for k in range(2, q + 1))
            assert direct_hold(q, n) == (Mq <= Wq - Wqm)
            cell1 += 1
    log(f"    passed ({cell1} (q,n) cells)")
    cert["checks"]["algebraic_reductions"] = {"cells": cell1, "q": [4, 40],
                                              "n": [2, 30], "status": "PASS"}

    # ------------------------------------------------------------------
    # 2. Literal definition vs closed form on grids
    # ------------------------------------------------------------------
    log("[2a] Literal (BT) vs closed form: q=4..70, all n=2..q+5 ...")
    cell2a = 0
    bad = 0
    for q in range(4, 71):
        for n in range(2, q + 6):
            h = direct_hold(q, n)
            ph = pred_hold(q, n)
            cell2a += 1
            if h != ph:
                bad += 1
                log(f"    MISMATCH q={q} n={n}: direct={h} pred={ph}")
    assert bad == 0
    log(f"    passed ({cell2a} cells, mismatches=0)")
    cert["checks"]["literal_q4_70"] = {"cells": cell2a, "mismatches": bad,
                                        "status": "PASS"}

    log("[2b] Literal (BT) vs closed form: q=201..300, all n=2..q+5 ...")
    cell2b = 0
    bad = 0
    for n in range(2, 306):
        qlo = max(201, n - 5)        # n <= q+5  <=> q >= n-5
        qhi = 300
        if qlo > qhi:
            continue
        res = direct_sweep_for_n(n, qlo, qhi)
        for q in range(qlo, qhi + 1):
            h = res[q]
            ph = pred_hold(q, n)
            cell2b += 1
            if h != ph:
                bad += 1
                if bad <= 10:
                    log(f"    MISMATCH q={q} n={n}: direct={h} pred={ph}")
    assert bad == 0
    log(f"    passed ({cell2b} cells, mismatches=0)")
    cert["checks"]["literal_q201_300"] = {"cells": cell2b, "mismatches": bad,
                                          "status": "PASS"}

    # ------------------------------------------------------------------
    # 3. Full q=4..200 table reconstructed from accepted m3 certificate
    # ------------------------------------------------------------------
    log("[3] Full q=4..200 table (20,882 cells) vs closed form ...")
    m3_sha = hashlib.sha256(open(M3_CERT, "rb").read()).hexdigest()
    m3 = json.load(open(M3_CERT))
    q4_60 = {int(k): set(v) for k, v in m3["q4_60_hold_sets"].items()}
    sh = {int(k): set(v) for k, v in m3["small_n_holds_q61_QMAX"].items()}
    sf = {int(k): set(v) for k, v in m3["small_n_fails_q61_QMAX"].items()}
    cell3 = 0
    bad = 0
    for q in range(4, 201):
        lo = (q + 3) // 2
        for n in range(2, q + 6):
            if q <= 60:
                actual = n in q4_60[q]
            else:
                if n < lo:
                    assert (n in sh[q]) != (n in sf[q])
                    actual = n in sh[q]
                elif n <= q - 2:
                    actual = True       # accepted E.2 middle interval
                elif n in (q - 1, q):
                    actual = False      # accepted E.3 boundary failures
                else:
                    actual = True       # accepted E.1 large n
            cell3 += 1
            if actual != pred_hold(q, n):
                bad += 1
                if bad <= 10:
                    log(f"    MISMATCH q={q} n={n}: cert={actual} "
                        f"pred={pred_hold(q, n)}")
    assert cell3 == 20882
    assert bad == 0
    log(f"    passed ({cell3} cells, mismatches=0; m3 cert sha {m3_sha[:16]}...)")
    cert["checks"]["full_table_q4_200"] = {
        "cells": cell3, "mismatches": bad, "m3_certificate_sha256": m3_sha,
        "status": "PASS"}

    # ------------------------------------------------------------------
    # 4. Analytic proof lemmas on finite ranges
    # ------------------------------------------------------------------
    log("[4a] Threshold non-integrality and spacing T_k-T_{k-1}>1 ...")
    cnt_t = 0
    for n in range(5, 81):
        m = n - 1
        N = n * n
        prev = None
        for k in range(3, 301):
            dk1 = comb(k + m, m - 1)      # d_{k+1}
            T = Fraction(n * (k + 1), m) - Fraction(N, dk1)
            assert T.denominator != 1, (n, k, T)
            if prev is not None:
                assert T - prev > 1, (n, k, T, prev)
            prev = T
            cnt_t += 1
    log(f"    passed ({cnt_t} threshold values checked)")
    cert["checks"]["threshold_nonintegrality_spacing"] = {
        "values": cnt_t, "n_range": [5, 80], "k_range": [3, 300],
        "status": "PASS"}

    log("[4b] Automatic inequalities d_n>mN (n>=6), 4*d_4>mN, no tie ...")
    cnt_i = 0
    for n in range(6, 201):
        m = n - 1
        mN = m * n * n
        assert comb(2 * m, m - 1) > mN, n
        cnt_i += 1
    for m in range(4, 201):
        N = (m + 1) ** 2
        mN = m * N
        d4 = comb(m + 3, 4)
        assert 4 * d4 > mN
        cnt_i += 1
    # no equality d_k*b = mN for k>=4 (the only non-integrality tie case)
    tie_hits = 0
    for m in range(4, 201):
        N = (m + 1) ** 2
        target = m * N
        k = 4
        while True:
            dk = comb(k + m - 1, m - 1)
            if dk > target:
                break
            for b in range(1, m):
                if dk * b == target:
                    tie_hits += 1
            k += 1
    assert tie_hits == 0
    log(f"    passed ({cnt_i} inequalities, tie_hits={tie_hits})")
    cert["checks"]["automatic_inequalities"] = {
        "inequalities": cnt_i, "tie_hits": tie_hits, "status": "PASS"}

    log("[4c] n=5 exception table ...")
    m, n = 4, 5
    N = n * n
    ex = {}
    for a in range(0, m - 1):
        for b in range(1, m - a):
            k = a * m + b
            dk = comb(k + m - 1, m - 1)
            q = a * n + b + 1
            ex[f"a={a},b={b}"] = {
                "k": k, "d_k": dk, "q": q,
                "condition_d_k_b_gt_mN": dk * b > N * m,
                "pred": pred_hold(q, n)}
    assert [q for q in range(4, 13) if pred_hold(q, 5)] == [8, 12]
    log(f"    n=5 holds in q=4..12: {[q for q in range(4,13) if pred_hold(q,5)]}")
    cert["checks"]["n5_exceptions"] = {"table": ex, "status": "PASS"}

    log("[4d] Hold counts formula and examples ...")
    counts = {}
    for n in range(5, 31):
        T = (n - 1) * (n - 2)
        hs = [q for q in range(4, T + 1) if pred_hold(q, n)]
        if n == 5:
            formula = 2
        else:
            formula = (n - 5) + (n - 3) * (n - 2) // 2
        assert len(hs) == formula, (n, len(hs), formula)
        counts[str(n)] = {"T": T, "holds_in_4_T": len(hs),
                          "holds_below_T": len([q for q in hs if q < T]),
                          "formula": formula}
    # small-n strip q=201..300 summary
    strip = {}
    for q in range(201, 301):
        hi = (q + 2 + 1) // 2         # n < ceil((q+2)/2)
        nh = [n for n in range(2, hi) if pred_hold(q, n)]
        strip[str(q)] = {"n_lt": hi, "hold_count": len(nh),
                         "holds": nh}
    # direct examples in the small-n strip
    examples = {}
    for (q, n) in [(201, 16), (210, 16), (201, 17), (206, 17), (207, 17),
                   (208, 17), (209, 17), (201, 68), (201, 5), (201, 100)]:
        examples[f"q={q},n={n}"] = {
            "pred": pred_hold(q, n),
            "in_strip": 2 <= n < (q + 3) // 2,
            "direct": direct_hold(q, n)}
    # the four listed direct examples are rechecked directly here
    for key, val in examples.items():
        assert val["direct"] == val["pred"], (key, val)
    log(f"    counts n=5..30 pass; strip q=201..300 hold counts stored")
    cert["checks"]["counts_and_examples"] = {
        "counts_n5_30": counts, "small_n_strip_q201_300": strip,
        "examples": examples, "status": "PASS"}

    # ------------------------------------------------------------------
    # Final certificate
    # ------------------------------------------------------------------
    cert["status"] = "ALL CHECKS PASSED"
    cert_path = os.path.join(HERE, "certificate.json")
    with open(cert_path, "w") as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    h = hashlib.sha256(open(cert_path, "rb").read()).hexdigest()
    log(f"Wrote {cert_path}")
    log(f"certificate.json SHA-256 = {h}")
    log("BOOLEAN SPORADIC CLASSIFICATION VERIFICATION PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
