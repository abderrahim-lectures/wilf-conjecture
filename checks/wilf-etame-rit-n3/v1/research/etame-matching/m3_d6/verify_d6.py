#!/usr/bin/env python3
"""Reproducible exact verifier for direction d6 (member m3, swarm smy1yt4d8).

Run:  python3 verify_d6.py
      python3 verify_d6.py --full-old       # also regress all old fp*.txt rows
All arithmetic is exact integer / Fraction; no floating point in assertions.
"""
import sys
import os
import glob
from fractions import Fraction

import value_wall as VW


def check_admissibility_controls():
    """Check simplified vs bit predicate on all a<=b, c, q=2..14."""
    cnt = 0
    for q in range(2, 15):
        for a in range(q):
            for b in range(a, q):
                for c in range(q):
                    if not VW.admissible_simplified(a, b, c, q):
                        continue
                    # simplified positive admissibility must be witnessed by bits
                    assert VW.admissible_bits(a, b, c, q, False), (q, a, b, c)
                    cnt += 1
    # For c in [0,q-1], implication is one way because bits can also realize
    # c=s0+1 when one of a,b=q-1 only via other bit choices?  Check exact
    # equivalence by direct comparison where simplified true; and count full
    # comparison over a small box.
    eq = 0
    for q in range(2, 11):
        for a in range(q):
            for b in range(a, q):
                for c in range(q):
                    for sp in (False, True):
                        if sp and a != b:
                            continue
                        x = VW.admissible_bits(a, b, c, q, sp)
                        y = VW.admissible_simplified(a, b, c, q)
                        # Note: the simplified predicate is for distinct residue
                        # pairs; self-pair bits additionally require da=db.
                        if not sp:
                            assert x == y, (q, a, b, c, x, y)
                        elif x:
                            assert y
                        eq += 1
    print(f"[A] admissibility controls: {cnt} simplified-positive witnesses, "
          f"{eq} bit/simplified comparisons OK")


def check_critical_m():
    """Verify the critical-m theorem directly on controls and samples."""
    # Direct sweep over m for F1/F2 at q=24..30 and family controls.
    samples = []
    for q in range(24, 31):
        samples.append((q, tuple([q - 2] + [3] * 3 + [2] * 5 + [1] * 5)))
        samples.append((q, tuple([q - 2] + [3] * 4 + [2] * 5 + [1] * 5)))
    # extra arbitrary partitions (positive/negative controls)
    samples += [
        (26, (25, 1)),
        (26, (24, 1, 1)),
        (26, (13, 12, 1)),
        (30, (29, 1, 1, 1)),
        (40, (38, 6, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1)),
    ]
    for q, lam in samples:
        h = len(lam)
        Delta = sum(lam)
        mm = VW.min_margin_partition(lam, q, M=20)
        # Direct sweep m=20..h+1+P (exact flows) find minimum
        P = h * (h + 1) // 2
        bestW = None
        best_m = None
        upper = max(20, h + 1 + P)
        for m in range(max(20, h + 1), upper + 1):
            B = VW.match_B(lam, q, m)
            W = m * Delta - B * (q + Delta)
            if bestW is None or W < bestW:
                bestW = W
                best_m = m
        assert bestW == mm["W_min"], (q, lam, bestW, mm)
        assert best_m >= mm["m"]
        # The formula's m* must be a minimizer; if equal minima later OK
        assert mm["B"] == mm["Binf"]
    # Positive/negative boundary controls for F1/F2 at q=25,26
    for q, expected1, expected2 in [(25, 4, 0), (26, -2, -7)]:
        r1 = VW.min_margin_partition(tuple([q - 2] + [3] * 3 + [2] * 5 + [1] * 5), q)
        r2 = VW.min_margin_partition(tuple([q - 2] + [3] * 4 + [2] * 5 + [1] * 5), q)
        assert (r1["W_min"], r2["W_min"]) == (expected1, expected2), (q, r1, r2)
    # Direct dual certificate for F1 q=26 and F2 q=26
    for lam, m, B0 in [
        (tuple([24] + [3] * 3 + [2] * 5 + [1] * 5), 20, 13),
        (tuple([24] + [3] * 4 + [2] * 5 + [1] * 5), 21, 14),
    ]:
        res = VW.match_B(lam, 26, m, return_dual=True)
        B, cert = res
        assert B == B0 and cert["cut"] == B0
    print("[B] critical-m theorem: direct sweeps and boundary controls OK")


def check_families():
    """Exact certificates for explicit infinite value-level wall families."""
    fams = [
        # name, A, mu, expected m0, Binf, B0, q_fail_threshold, sparse_from
        ("F1", 2, [3] * 3 + [2] * 5 + [1] * 5, 20, 13, 8, 26, 26),
        ("F2", 2, [3] * 4 + [2] * 5 + [1] * 5, 21, 14, 9, 26, 26),
        ("G1(A=2,mu=6^2 3^4 2^3 1^5)", 2,
         [6, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 21, 14, 9, 34, 34),
        ("G2(A=3,mu=10^2 9 8^2 7^2 6 5 4^3 3 2^2)", 3,
         [10, 10, 9, 8, 8, 7, 7, 6, 5, 4, 4, 4, 3, 2, 2], 21, 15, 11, 58, 87),
        ("G3(A=4,mu=12^3 8^3 7 6^2 4^2 3^4)", 4,
         [12, 12, 12, 8, 8, 8, 7, 6, 6, 4, 4, 3, 3, 3, 3], 23, 15, 9, 109, 96),
    ]
    out = []
    for name, A, mu, exp_m, exp_Binf, exp_B0, qfail_exp, sparse_from in fams:
        mu = sorted(mu, reverse=True)
        r = len(mu)
        s = sum(mu)
        Bmax = mu[0]
        # Structural hypotheses H1-H3 at test q values
        qs = sorted(set([max(20, qfail_exp, 2 * Bmax + 2), 26, 34, 40, 58, 87, 100, 150]))
        for q in qs:
            if q < Bmax + 2 * A + 2:
                continue
            lam = tuple([q - A] + mu)
            res = VW.min_margin_partition(lam, q)
            assert res["B0"] == exp_B0, (name, q, res)
            assert res["Binf"] == exp_Binf, (name, q, res)
            m0 = res["m"]
            C = 2 * exp_Binf - m0
            const = (s - A) * (m0 - exp_Binf)
            assert res["W_min"] == const - C * q, (name, q, res, const, C)
            if C > 0 and const > 0:
                qfail = const // C + 1
                assert (res["W_min"] < 0) == (q >= qfail), (name, q, res, qfail)
            if q == qs[0]:
                # exact dual certificate at minimal m
                B, cert = VW.match_B(lam, q, m0, return_dual=True)
                assert B == exp_Binf and cert["cut"] == B
        # verify structural hypotheses constants
        assert qfail_exp == const // C + 1
        out.append((name, A, r, s, m0, exp_Binf, exp_B0, C, const, qfail_exp,
                    sparse_from))
    print("[C] explicit persistent value-level wall families:")
    for row in out:
        print("   ", row)
    # direct exact spot certificates (failure and nearby pass)
    for name, A, mu, q, m, expect_W in [
        ("F1", 2, [3] * 3 + [2] * 5 + [1] * 5, 26, 20, -2),
        ("F1", 2, [3] * 3 + [2] * 5 + [1] * 5, 25, 20, 4),
        ("F2", 2, [3] * 4 + [2] * 5 + [1] * 5, 26, 21, -7),
        ("F2", 2, [3] * 4 + [2] * 5 + [1] * 5, 25, 21, 0),
        ("G1", 2, [6, 6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 34, 21, -7),
        ("G2", 3, [10, 10, 9, 8, 8, 7, 7, 6, 5, 4, 4, 4, 3, 2, 2], 58, 21, -6),
        ("G3", 4, [12, 12, 12, 8, 8, 8, 7, 6, 6, 4, 4, 3, 3, 3, 3], 109, 23, -3),
        ("G3", 4, [12, 12, 12, 8, 8, 8, 7, 6, 6, 4, 4, 3, 3, 3, 3], 108, 23, 4),
    ]:
        lam = tuple([q - A] + mu)
        r = VW.direct_margin(lam, q, m)
        assert r["W"] == expect_W, (name, q, m, r, expect_W)
    # Negative control: ordinary partition lambda=(1) is not a wall at q=26
    r = VW.direct_margin((1,), 26, 20)
    assert r["W"] > 0
    print("    direct positive/negative spot certificates OK")


def check_typed_relaxation():
    """Show F1/F2 still fail the delta-bit typed value-level relaxation."""
    for q in range(26, 41):
        # F1 typing: all 14 positive parts type 1; five zero targets type 0.
        pt1 = {q - 2: (0, 1), 3: (0, 3), 2: (0, 5), 1: (0, 5)}
        B, cert = VW.typed_match_B(pt1, 5, 0, q, 20, return_dual=True)
        assert B == 13 and cert["cut"] == 13
        # F2
        pt2 = {q - 2: (0, 1), 3: (0, 4), 2: (0, 5), 1: (0, 5)}
        B2, cert2 = VW.typed_match_B(pt2, 5, 0, q, 21, return_dual=True)
        assert B2 == 14 and cert2["cut"] == 14
        # explicit typed admissibility witnesses used by the matching
        assert VW.typed_admissible(q - 2, 1, 1, 1, 0, 0, q, False)
        assert VW.typed_admissible(q - 2, 1, 2, 1, 1, 1, q, False)
        assert VW.typed_admissible(q - 2, 1, 3, 1, 2, 1, q, False)
    # Negative control: all-positive type0 typing loses the s0+1 edges.
    # For F1 at q=26 it cannot reach 13 (we compute exactly).
    pt0 = {24: (1, 0), 3: (3, 0), 2: (5, 0), 1: (5, 0)}
    B0 = VW.typed_match_B(pt0, 5, 0, 26, 20)
    assert B0 < 13, B0
    # Exact symbolic thresholds
    assert Fraction(110, 26 + 11) < 3
    assert Fraction(21, 2) + Fraction(525, 2 * (2 * 26 + 25)) < 14
    print(f"[D] delta-bit typed relaxation: F1=13, F2=14 for q=26..40 "
          f"(type0 control F1 B={B0}<13); floors fail for all q>=26")


def check_old_regression(full=False):
    """Optional regression against the previously saved q=26..40 failure rows."""
    pat = os.path.join(os.path.dirname(__file__), "..", "..", "..",
                       ".ultramath", "smxwhtr8z", "m3", "fp*.txt")
    files = sorted(glob.glob(pat))
    if not files:
        print("[E] old fp*.txt not found; skipping regression")
        return
    # Parse only q=26,27 unless full
    want_q = None if full else {26, 27}
    parts = {}
    nlines = 0
    for fn in files:
        base = os.path.basename(fn)
        try:
            qfile = int(base[2:-4])
        except Exception:
            continue
        if want_q is not None and qfile not in want_q:
            continue
        for line in open(fn):
            if not line.startswith("FP"):
                continue
            t = line.split()
            q = int(t[1]); D = int(t[2]); m = int(t[3]); fl = int(t[4]); B = int(t[5])
            lam = tuple(int(x) for x in t[6].split(","))
            parts.setdefault((q, lam), []).append((m, B, D, fl))
            nlines += 1
    checked = 0
    for (q, lam), rows in sorted(parts.items()):
        # old failure rows all have W_bound < 0
        for m, B, D, fl in rows:
            assert D == sum(lam)
            assert B > fl and m * D - B * (q + D) < 0
        # critical-m recomputation
        rr = VW.min_margin_partition(lam, q)
        assert rr["W_min"] < 0, (q, lam, rr)
        # the saved sweep lists every failing m in its range; the critical m*
        # must be present and must attain the minimum W_bound among saved rows
        m_to_W = {m: m * D - B * (q + D) for m, B, D, fl in rows}
        assert rr["m"] in m_to_W, (q, lam, rr["m"], sorted(m_to_W)[:5])
        assert min(m_to_W.values()) == rr["W_min"], (q, lam, rr, min(m_to_W.values()))
        # structure H1-H3 (for saved rows) and persistent-core linear formula
        a1 = lam[0]; A = q - a1; mu = lam[1:]
        if mu:
            assert A in (1, 2)
            assert 2 * mu[0] <= q - 2
            assert q >= mu[0] + 2 * A + 2
            s = sum(mu)
            m0 = rr["m"]
            C = 2 * rr["Binf"] - m0
            const = (s - A) * (m0 - rr["Binf"])
            assert rr["W_min"] == const - C * q, (q, lam, rr, const, C)
        checked += 1
    print(f"[E] old regression: {checked} distinct (q,lambda) pairs "
          f"in {nlines} saved FP rows OK" + (" (full)" if full else " (q=26,27)"))


def main():
    full = "--full-old" in sys.argv
    check_admissibility_controls()
    check_critical_m()
    check_families()
    check_typed_relaxation()
    check_old_regression(full=full)
    print("ALL D6 CHECKS PASSED")


if __name__ == "__main__":
    main()
