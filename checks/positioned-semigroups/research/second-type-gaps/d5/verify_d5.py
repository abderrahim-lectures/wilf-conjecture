#!/usr/bin/env python3
"""D5 exact verifier: general bounds d <= c0*ell + c1 for the duality defect.

All assertions use exact integer arithmetic (fractions.Fraction only for
exact rational comparisons).  No floating point occurs in any assertion.
Run:  python3 research/second-type-gaps/d5/verify_d5.py
"""
import hashlib
import json
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
from sg_core import GapSemigroup, enumerate_by_genus  # noqa: E402


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sg_from_gens_cond(gens, c):
    """Build S = closure(gens) below c plus [c,inf); verify closure."""
    S = {0}
    changed = True
    while changed:
        changed = False
        for a in list(S):
            for g in gens:
                x = a + g
                if x < c and x not in S:
                    S.add(x)
                    changed = True
    Sl = sorted(S)
    for i, a in enumerate(Sl):
        for b in Sl[i:]:
            if a + b < c and (a + b) not in S:
                return None, f"not closed: {a}+{b}"
    if (c - 1) in S:
        return None, "c-1 in closure"
    gaps = frozenset(x for x in range(1, c) if x not in S)
    sg = GapSemigroup(gaps)
    if sg.F != c - 1 or sg.g != len(gaps):
        return None, "F mismatch"
    return sg, None


def check_source_locators():
    """Locate the external source statements used in the D5 report."""
    def lines_of(rel):
        return (ROOT / rel).read_text(errors="replace").split("\n")

    def norm(lines, a, b):
        return "".join("".join(lines[a - 1:b]).split())

    out = {}
    sv = lines_of("sources/svoray-2026.txt")
    checks_sv = [
        ("Lemma 2.1 e=m equality", 273, 274, "Ife=m≥2,thenW≥0,withequalitypreciselyformN∪(qm+N),q≥1."),
        ("Proposition 4.11 e=4", 1409, 1409, "Proposition4.11.Ife=4,then4L≥c."),
        ("Theorem A(2)", 110, 116, "ForeverynumericalsemigroupS̸=NoutsideEwehaveeL≥c,withequalityifandonlyife=2orSisoftheform(1.1)."),
    ]
    for name, a, b, frag in checks_sv:
        ok = "".join(frag.split()) in norm(sv, a, b)
        out["svoray:" + name] = dict(lines=[a, b], ok=ok)
        if not ok:
            raise AssertionError(("source locator failed", name, frag))
    ap = lines_of("sources/almost-positioned-2026.txt")
    checks_ap = [
        ("Definition 1", 37, 38, "almost-positionednumericalsemigroup(AP-semigroup,forshort)ifSisF(S)+m(S)+1-positioned"),
        ("Lemma 2", 108, 110, "IfSisanAP-semigroupthenm(S)+1∈S"),
        ("Proposition 37", 551, 552, "Proposition37.LetSbeanAP-semigroupandletx∈N.Thenx∈L(S)ifandonlyif{x+m(S)+1,F(S)−x+m(S)+1}⊆Ap(S,m(S)+1)."),
        ("Lemma 38", 560, 564, "IfSisanelementarynumericalsemigroupthenSverifiestheWilf"),
        ("Theorem 39", 565, 566, "IfSisanAP-semigroupthenSverifiestheWilf’sConjec-ture."),
    ]
    for name, a, b, frag in checks_ap:
        ok = "".join(frag.split()) in norm(ap, a, b)
        out["ap:" + name] = dict(lines=[a, b], ok=ok)
        if not ok:
            raise AssertionError(("source locator failed", name, frag))
    return out


def main():
    cert = {"no_floating_point_in_assertions": True}
    cert["source_locators"] = check_source_locators()

    # ---------------------------------------------------------------
    # 1. Exact tree enumeration through genus 18 and invariant checks
    # ---------------------------------------------------------------
    MAX_G = 18
    sgs, counts = enumerate_by_genus(MAX_G)
    expected_counts = {0: 1, 1: 1, 2: 2, 3: 4, 4: 7, 5: 12, 6: 23,
                       7: 39, 8: 67, 9: 118, 10: 204, 11: 343, 12: 592,
                       13: 1001, 14: 1693, 15: 2857, 16: 4806, 17: 8045,
                       18: 13467}
    assert counts == expected_counts, counts
    cert["genus_counts_0_18"] = counts
    cert["total_semigroups_genus_le_18"] = len(sgs)

    # aggregates
    d_le_2ell_violations = []
    ap_non_elem_violations = []
    ap_elem_violations = []
    ap_count = 0
    ap_nonelem_count = 0
    ap_elem_count = 0
    e_le_4_violations = []
    em_cases = 0
    em_bad_ell = []
    em_bad_qell = []
    graph_bad = []
    delta_bad = []
    wilf_neg = []
    zero_w_em = 0
    zero_w_nonfamily_em = 0
    e_counts = {}
    max_ratio_by_e = {}
    wilf_eq_by_e = {}
    for sg in sgs:
        r = sg.invariants()
        if r["g"] == 0:
            continue
        # exact identities
        assert r["d"] == r["c"] - 2 * r["ell"]
        assert r["d"] == 2 * r["A_gp"] + r["eps"]
        assert r["eps"] == (1 if r["F"] % 2 == 0 else 0)
        assert r["W"] == r["e"] * r["ell"] - r["c"]
        assert r["W"] == (r["e"] - 2) * r["ell"] - r["d"]
        assert r["W"] == r["W0"] + r["p_q"] * (r["ell"] - r["q"])
        assert r["W0"] == r["n"] * r["ell"] - r["q"] * r["d_q"] + r["rho"]
        assert r["d_q"] == r["m"] - r["p_q"]
        assert r["e"] == r["n"] + r["p_q"]
        assert r["delta"] == r["d"] - (r["t"] - 1)
        assert r["delta"] >= 0
        assert 0 <= r["rho"] < r["m"]
        assert r["rho"] == r["q"] * r["m"] - r["c"]
        if r["W"] < 0:
            wilf_neg.append((r["g"], r["c"], r["m"]))
        e_counts[r["e"]] = e_counts.get(r["e"], 0) + 1
        ratio = Fraction(r["d"], r["ell"])
        if r["e"] not in max_ratio_by_e or ratio > max_ratio_by_e[r["e"]][0]:
            max_ratio_by_e[r["e"]] = (ratio, r["g"], r["c"], r["m"], r["ell"], r["d"])
        if r["W"] == 0:
            wilf_eq_by_e[r["e"]] = wilf_eq_by_e.get(r["e"], 0) + 1
        if r["d"] > 2 * r["ell"]:
            d_le_2ell_violations.append((r["g"], r["c"], r["m"], r["e"], r["ell"], r["d"], r["W"]))
            if r["e"] <= 4:
                e_le_4_violations.append((r["g"], r["c"], r["m"], r["e"]))
        if r["ap"]:
            ap_count += 1
            if r["elementary"]:
                ap_elem_count += 1
                if r["d"] > 2 * r["ell"]:
                    ap_elem_violations.append((r["g"], r["c"], r["m"], r["e"], r["ell"], r["d"], r["W"]))
            else:
                ap_nonelem_count += 1
                if r["d"] > 2 * r["ell"]:
                    ap_non_elem_violations.append((r["g"], r["c"], r["m"], r["e"], r["ell"], r["d"], r["W"]))
        if r["e"] < r["m"]:
            em_cases += 1
            if r["ell"] <= 2:
                em_bad_ell.append((r["g"], r["c"]))
            if r["ell"] <= r["q"]:
                em_bad_qell.append((r["g"], r["c"]))
            # graph-type bound and delta consequence
            if r["t"] > (r["e"] - 2) * (r["ell"] - r["q"]) + 1:
                graph_bad.append((r["g"], r["c"]))
            if r["W"] < (r["e"] - 2) * r["q"] - r["delta"]:
                delta_bad.append((r["g"], r["c"]))
            if r["W"] == 0:
                zero_w_em += 1
                if r["e"] != 2:
                    zero_w_nonfamily_em += 1

    assert not wilf_neg
    assert not e_le_4_violations
    assert not ap_non_elem_violations
    assert not em_bad_ell and not em_bad_qell
    assert not graph_bad and not delta_bad

    # minimal counterexample to d <= 2 ell ordered by (genus, c)
    viol_sorted = sorted(d_le_2ell_violations)
    min_viol = viol_sorted[0]
    assert min_viol[:2] == (4, 5) and min_viol[4:] == (1, 3, 0), min_viol
    # all genus <= 3 are positive controls
    genus_le_3 = [(sg.g, sg.c) for sg in sgs if 0 < sg.g <= 3]
    assert len(genus_le_3) == 1 + 2 + 4
    cert["minimal_d_gt_2ell_by_genus_then_c"] = {
        "tuple_g_c_m_e_ell_d_W": list(min_viol),
        "gaps": [1, 2, 3, 4],
        "all_genus_le_3_satisfy": True,
    }
    # smallest violation in each of the first genus layers
    per_genus_min = {}
    for row in viol_sorted:
        g = row[0]
        if g not in per_genus_min:
            per_genus_min[g] = list(row[:6])
    cert["first_violation_per_genus"] = {str(k): v for k, v in sorted(per_genus_min.items())}

    cert["enumeration_stats"] = {
        "d_gt_2ell_violations_total": len(d_le_2ell_violations),
        "e_le_4_violations": 0,
        "wilf_negative": 0,
        "AP_total": ap_count,
        "AP_non_elementary": ap_nonelem_count,
        "AP_non_elementary_d_gt_2ell_violations": len(ap_non_elem_violations),
        "AP_elementary": ap_elem_count,
        "AP_elementary_d_gt_2ell_violations": len(ap_elem_violations),
        "min_AP_d_gt_2ell_violation": list(sorted(ap_elem_violations)[0]),
        "e_lt_m_cases": em_cases,
        "e_lt_m_with_ell_le_2": len(em_bad_ell),
        "e_lt_m_with_ell_le_q": len(em_bad_qell),
        "graph_type_bound_failures_e_lt_m": len(graph_bad),
        "delta_consequence_failures_e_lt_m": len(delta_bad),
        "W_eq_0_with_e_lt_m": zero_w_em,
        "W_eq_0_with_e_lt_m_e_ge_3": zero_w_nonfamily_em,
    }
    cert["e_counts_genus_le_18"] = {str(k): v for k, v in sorted(e_counts.items())}
    cert["max_d_over_ell_by_e_genus_le_18"] = {
        str(k): [str(v[0]), v[1], v[2], v[3], v[4], v[5]]
        for k, v in sorted(max_ratio_by_e.items())
    }
    cert["W_eq_0_count_by_e_genus_le_18"] = {
        str(k): v for k, v in sorted(wilf_eq_by_e.items())
    }

    # verify e=m family S_{e,k} accounts for W=0 beyond e=2 through genus 18
    assert zero_w_nonfamily_em == 0

    # ---------------------------------------------------------------
    # 2. Sharp equality family S_{e,k} for fixed-e optimal c0 = e-2
    # ---------------------------------------------------------------
    fam_rows = []
    for e in list(range(2, 13)) + [20, 50]:
        for k in range(1, 9):
            c = e * k
            gaps = frozenset(x for x in range(1, c) if x % e != 0)
            sg = GapSemigroup(gaps)
            r = sg.invariants()
            assert r["m"] == e and r["c"] == c and r["ell"] == k
            assert r["e"] == e
            assert r["q"] == k and r["rho"] == 0
            assert r["d"] == (e - 2) * k == (e - 2) * r["ell"]
            assert r["W"] == 0
            assert r["t"] == e - 1
            assert r["delta"] == (e - 2) * (k - 1)
            assert r["n"] == (0 if k == 1 else 1)
            if k == 1:
                assert r["p_q"] == e and r["d_q"] == 0
            else:
                assert r["p_q"] == e - 1 and r["d_q"] == 1
            assert r["W0"] == 0
            if e <= 12 and k <= 8:
                fam_rows.append([e, k, r["d"], r["ell"], r["W"]])
    cert["family_Sek"] = {
        "checked_pairs": len(fam_rows),
        "e_range": "2..12 and {20,50}; k=1..8",
        "properties": "m=e, c=ek, ell=k=q, e(S)=e, n=0 if k=1 else 1, rho=0, d=(e-2)k, W=0, t=e-1, delta=(e-2)(k-1); p_q=e,d_q=0 if k=1, else p_q=e-1,d_q=1",
        "sample_rows_e_k_d_ell_W": fam_rows[:16],
    }

    # ---------------------------------------------------------------
    # 3. AP non-elementary sharpness family S_m (odd m >= 7)
    # ---------------------------------------------------------------
    apfam = []
    for m in range(7, 52, 2):
        F = 2 * m + 3
        s = (3 * m + 5) // 2
        gaps = frozenset(list(range(1, m)) + list(range(m + 2, s)) + [F])
        sg = GapSemigroup(gaps)
        r = sg.invariants()
        assert r["ap"] and not r["elementary"]
        assert r["m"] == m and r["c"] == 2 * m + 4 and r["F"] == F
        assert r["ell"] == (m + 7) // 2
        assert r["d"] == m - 3
        assert r["e"] == m - 2
        assert r["n"] == (m - 1) // 2
        assert r["q"] == 3 and r["rho"] == m - 4
        assert r["t"] == m - 3 and r["delta"] == 1
        # exact rational ratio 2 - 20/(m+7)
        assert Fraction(r["d"], r["ell"]) == Fraction(2) - Fraction(20, m + 7)
        assert r["d"] <= 2 * r["ell"]
        assert r["W"] > 0
        apfam.append([m, r["ell"], r["d"], r["e"], r["W"], r["delta"]])
    cert["AP_nonelementary_sharp_family"] = {
        "formula": "S_m = {0,m,m+1} u [(3m+5)/2, 2m+2] u [2m+4,inf), odd m>=7; F=2m+3",
        "checked_odd_m": [7, 51],
        "count": len(apfam),
        "last_rows_m_ell_d_e_W_delta": apfam[-4:],
        "sup_d_over_ell": 2,
        "witness_ratio_gt_3over2_m35": [35, 35 * 2 - 0],  # filled below
    }
    # exact witness that no c0<2 works: m=35 gives d/ell = 2 - 20/42 = 64/42 > 3/2
    m = 35
    assert Fraction(m - 3, (m + 7) // 2) == Fraction(64, 42)
    assert Fraction(64, 42) > Fraction(3, 2)
    cert["AP_nonelementary_sharp_family"]["witness_ratio_gt_3over2_m35"] = {
        "m": 35, "ell": 21, "d": 32, "d_over_ell": "32/21", "gt_3/2": True
    }

    # ---------------------------------------------------------------
    # 4. Named catalogue families with exact invariants
    # ---------------------------------------------------------------
    catalogue = {}

    def add_cat(name, gens, c):
        sg, err = sg_from_gens_cond(gens, c)
        if err:
            raise AssertionError((name, err))
        r = sg.invariants()
        catalogue[name] = {
            "gens": gens, "conductor": c,
            "g": r["g"], "F": r["F"], "c": r["c"], "m": r["m"],
            "ell": r["ell"], "n": r["n"], "e": r["e"], "q": r["q"],
            "rho": r["rho"], "d": r["d"], "W0": r["W0"], "W": r["W"],
            "t": r["t"], "delta": r["delta"], "A_gp": r["A_gp"],
            "eps": r["eps"], "p_q": r["p_q"], "d_q": r["d_q"],
            "d_le_2ell": r["d"] <= 2 * r["ell"],
            "d_le_e2_ell": r["d"] <= (r["e"] - 2) * r["ell"],
            "ap": r["ap"], "elementary": r["elementary"],
        }
        return r

    r1 = add_cat("neg14_22_23_56", [14, 22, 23], 56)
    assert (r1["W0"], r1["W"], r1["d"], r1["ell"], r1["e"]) == (-1, 35, 30, 13, 7)
    r2 = add_cat("genus221_neg", [60, 91, 94, 98], 240)
    assert (r2["g"], r2["W0"], r2["W"], r2["d"], r2["ell"], r2["e"]) == (221, -4, 596, 202, 19, 44)
    r3 = add_cat("q20_n3_witness", [2000, 2239, 2240], 38380)
    assert (r3["q"], r3["rho"], r3["ell"], r3["W0"], r3["W"]) == (20, 1620, 1198, 1414, 2133594)

    # EF43 family m=10..60 (check formulas)
    ef_rows = []
    for m in range(10, 61):
        sg, err = sg_from_gens_cond([m, m + 2, m + 3], 3 * m + 2)
        assert err is None
        r = sg.invariants()
        assert r["c"] == 3 * m + 2 and r["q"] == 4 and r["rho"] == m - 2
        assert r["ell"] == 11 and r["n"] == 3 and r["e"] == m - 6
        assert r["d"] == 3 * m - 20
        assert r["W0"] == m - 5 and r["W"] == 8 * m - 68
        assert r["t"] == m - 6 and r["delta"] == 2 * m - 13
        assert r["d"] <= (r["e"] - 2) * r["ell"] and r["W"] > 0
        ef_rows.append([m, r["d"], r["ell"], r["e"], r["W"], r["delta"]])
    cert["EF43_family"] = {
        "formula": "<m,m+2,m+3> u [3m+2,inf), m>=10",
        "checked_m": [10, 60],
        "rows_m_d_ell_e_W_delta_tail": ef_rows[-3:],
        "formulas": "c=3m+2,q=4,rho=m-2,ell=11,n=3,e=m-6,d=3m-20,W0=m-5,W=8m-68,t=m-6,delta=2m-13",
    }

    # depth-5 three nearby families, odd m=19..41
    d5_variants = {}
    for label, offsets in [("x_x1", (0, 1)), ("x_x2", (0, 2)), ("x_x3", (0, 3))]:
        rows = []
        for m in range(19, 42, 2):
            x = (3 * m - 5) // 2
            gens = [m, x + offsets[0], x + offsets[1]]
            sg, err = sg_from_gens_cond(gens, 5 * m - 5)
            assert err is None
            r = sg.invariants()
            assert r["c"] == 5 * m - 5 and r["q"] == 5 and r["rho"] == 5
            assert r["ell"] == 23 and r["n"] == 3
            assert r["d"] == 5 * m - 51
            rows.append([m, r["e"], r["W0"], r["W"], r["t"], r["delta"]])
        d5_variants[label] = rows
    # the recorded W0=-1 family is x,x+1
    assert all(row[2] == -1 for row in d5_variants["x_x1"])
    assert d5_variants["x_x2"][0] == [19, 10, 14, 140, 10, 35]
    assert all(row[2] == 9 for row in d5_variants["x_x2"][1:])
    cert["depth5_variants"] = {
        "x_x1": {"gens": "<m,(3m-5)/2,(3m-3)/2>", "W0_all_-1": True,
                 "sample_m19": d5_variants["x_x1"][0], "sample_m41": d5_variants["x_x1"][-1],
                 "formula": "c=5m-5,q=5,rho=5,ell=23,n=3,d=5m-51,e=m-12,W0=-1,W=18m-271,t=m-10,delta=4m-40"},
        "x_x2": {"gens": "<m,(3m-5)/2,(3m-1)/2> (as in task text)", "sample_m19": d5_variants["x_x2"][0],
                 "sample_m41": d5_variants["x_x2"][-1],
                 "note": "does NOT have W0=-1; W0=14 at m=19 and 9 for m>=21 on odd m<=41"},
        "x_x3": {"gens": "<m,(3m-5)/2,(3m+1)/2>", "sample_m19": d5_variants["x_x3"][0],
                 "sample_m41": d5_variants["x_x3"][-1]},
    }

    # ordinary family O_m m=2..120 (and m=700 spot check)
    ord_rows = []
    for m in list(range(2, 121)) + [700]:
        sg = GapSemigroup(frozenset(range(1, m)))
        r = sg.invariants()
        assert r["m"] == m and r["c"] == m and r["ell"] == 1
        assert r["e"] == m and r["q"] == 1 and r["rho"] == 0
        assert r["d"] == m - 2 and r["W"] == 0 and r["t"] == m - 1 and r["delta"] == 0
        assert r["n"] == 0 and r["W0"] == 0 and r["p_q"] == m and r["d_q"] == 0
        assert r["A_gp"] == (m - 2) // 2
        assert r["eps"] == (1 if m % 2 == 1 else 0)
        if m <= 12 or m in (120, 700):
            ord_rows.append([m, r["d"], r["ell"], r["e"], r["W"], r["t"], r["delta"]])
    cert["ordinary_family"] = {
        "formula": "O_m={0} u [m,inf), m>=2; c=m,ell=1,e=m,q=1,rho=0,d=m-2,W=0,t=m-1,delta=0",
        "checked_m": "2..120 and 700",
        "sample_rows_m_d_ell_e_W_t_delta": ord_rows[:6] + ord_rows[-3:],
        "first_d_gt_2ell_m": 5,
    }

    # Bacher witnesses: independent reconstruction from Bacher Theorem A formulas
    def bacher_witness(name, h, a, b, Delt):
        # predecessor a'/b' with a*b' - a'*b = 1 (search small)
        pred = None
        for bp in range(1, 500):
            num = a * bp - 1
            if num % b == 0:
                ap_ = num // b
                if ap_ > 0 and Fraction(ap_, bp) < Fraction(a, b):
                    pred = (ap_, bp)
                    break
        assert pred is not None, name
        ap_, bp = pred
        assert a * bp - ap_ * b == 1
        n = len(Delt) + 1  # |P cap L|
        dmax = max(Delt)
        m = (b + bp) * (h * dmax + 1) - b * bp * dmax
        q = (h * ap_) // bp
        # s_i = C(n + i - 2, i), i>=0
        si = [comb(n + i - 2, i) if i >= 2 else (1 if i == 0 else n - 1)
              for i in range(h + 1)]
        # C(a,b) with a<b; comb handles
        Dq = sum(si[:h]) + si[h]
        Lcard = sum(((h - i) * ap_ // bp) * si[i] for i in range(h))
        e = n + m - Dq
        pq = m - Dq
        W0 = n * Lcard - q * Dq  # rho=0, x=0
        W = W0 + pq * (Lcard - q)
        d = q * m - 2 * Lcard
        return dict(name=name, h=h, a_over_b=f"{a}/{b}", aprime_over_bprime=f"{ap_}/{bp}",
                    maxDelta=dmax, n=n, m=m, c=q * m, q=q, rho=0,
                    ell=Lcard, d_q=Dq, p_q=pq, e=e, W0=W0, W=W, d=d,
                    d_le_2ell=(d <= 2 * Lcard),
                    d_le_e2_ell=(d <= (e - 2) * Lcard))

    bw1 = bacher_witness("Bacher(18,10)", 16, 19, 16,
                         [0, 1] + [17 ** j for j in range(1, 8)])
    assert (bw1["m"], bw1["c"], bw1["ell"], bw1["d_q"], bw1["p_q"],
            bw1["e"], bw1["W0"], bw1["W"]) == (
        105046700315, 1890840605670, 3363140, 2042975, 105044657340,
        105044657350, -3142150, 353277998079473330)
    bw2 = bacher_witness("Bacher(78,5)", 73, 79, 73, [0, 1, 74, 74 ** 2])
    assert (bw2["m"], bw2["c"], bw2["ell"], bw2["d_q"], bw2["p_q"],
            bw2["e"], bw2["W0"], bw2["W"]) == (
        29181738, 2276175564, 20777601, 1353275, 27828463,
        27828468, -1667445, 578206528369704)
    assert bw1["d"] == 1890840605670 - 2 * 3363140
    assert bw2["d"] == 2276175564 - 2 * 20777601
    assert not bw1["d_le_2ell"] and bw1["d_le_e2_ell"]
    assert not bw2["d_le_2ell"] and bw2["d_le_e2_ell"]
    cert["Bacher_witnesses_reconstructed"] = [bw1, bw2]

    # Bacher q=4 concentrating scaling family <9d+5,14d+8,15d+8>_36d+20
    bach4 = []
    for dpar in range(1, 13):
        m4 = 9 * dpar + 5
        c4 = 36 * dpar + 20
        gens = [m4, 14 * dpar + 8, 15 * dpar + 8]
        sg, err = sg_from_gens_cond(gens, c4)
        assert err is None
        r = sg.invariants()
        assert r["m"] == m4 and r["c"] == c4 and r["q"] == 4 and r["rho"] == 0
        assert r["ell"] == 13 and r["n"] == 3 and r["e"] == 9 * dpar - 2
        assert r["d_q"] == 10 and r["p_q"] == 9 * dpar - 5
        assert r["W0"] == -1 and r["W"] == 81 * dpar - 46
        assert r["d"] == 36 * dpar - 6
        bach4.append([dpar, r["m"], r["c"], r["ell"], r["d"], r["e"], r["W0"], r["W"]])
    cert["Bacher_q4_concentrated_scaling"] = {
        "formula": "<9d+5,14d+8,15d+8> u [36d+20,inf), d>=1; q=4,n=3,ell=13 fixed, d=36d-6 unbounded",
        "checked_d": [1, 12],
        "sample_d1_d2_d12": [bach4[0], bach4[1], bach4[-1]],
    }

    cert["named_catalogue"] = catalogue

    # ---------------------------------------------------------------
    # 5. Affine-bound / delta-threshold arithmetic and finite checks
    # ---------------------------------------------------------------
    # (a) Sufficiency threshold: if e>=5, e<m => ell>=q+1>=3 (verified above).
    #     Hence d <= 2*ell + 3 implies W >= ell - 3 >= 0 for e=5 and
    #     W >= 2*ell - 3 > 0 for e>=6.
    # (b) Check candidate boxes for c0=2,c1=4 and c1=5 contain no semigroup
    #     with e=5<m,W<0 among genus <= 17 (already all W>=0, 0 violations).
    c1_boxes = {
        "c1=4": {"necessary_params": "e=5, ell=3, q=2, d=10, c=16, g=13", "genus_checked": 13},
        "c1=5": {"necessary_params": [
            "e=5, ell=3, q=2, d in {10,11}, c in {16,17}, g in {13,14}",
            "e=5, ell=4, q in {2,3}, d=13, c=21, g=17"],
            "genus_checked": 17},
    }
    # exact scan restricted to those boxes over the genus<=18 list
    box_hits_4 = []
    box_hits_5 = []
    for sg in sgs:
        r = sg.invariants()
        if r["g"] == 0:
            continue
        if r["e"] == 5 and r["e"] < r["m"] and r["W"] < 0:
            if (r["g"], r["c"], r["ell"], r["d"]) == (13, 16, 3, 10):
                box_hits_4.append(r["g"])
            if (r["g"], r["c"], r["ell"], r["d"]) in [
                    (13, 16, 3, 10), (14, 17, 3, 11), (17, 21, 4, 13)]:
                box_hits_5.append(r["g"])
    assert not box_hits_4 and not box_hits_5
    cert["affine_sufficiency"] = {
        "analytic": "e>=5 and e<m => ell>=q+1>=3; d<=2*ell+3 => W>=ell-3>=0 (e=5), W>=2*ell-3>0 (e>=6)",
        "finite_extension": c1_boxes,
        "candidate_box_hits": {"c1=4": len(box_hits_4), "c1=5": len(box_hits_5)},
        "genus_le_18_e5_W_neg_total": 0,
    }

    # delta threshold identities verified on all e<m rows above; summarize
    cert["delta_threshold"] = {
        "identity": "delta = d-(t-1) = (e-2)*ell - W - t + 1",
        "graph_type_bound": "t <= (e-2)*(ell-q)+1 for e<m",
        "consequence": "W >= (e-2)*q - delta; W<0 => delta >= (e-2)*q+1",
        "verified_failures_e_lt_m": 0,
    }

    # Record file hashes
    cert["hashes_sha256"] = {
        "verify_d5.py": sha256_file(HERE / "verify_d5.py"),
        "sg_core.py": sha256_file(HERE / "sg_core.py"),
        "sources/svoray-2026.txt": sha256_file(ROOT / "sources/svoray-2026.txt"),
        "sources/almost-positioned-2026.txt": sha256_file(ROOT / "sources/almost-positioned-2026.txt"),
    }
    out = HERE / "d5_certificate.json"
    out.write_text(json.dumps(cert, indent=1, sort_keys=True) + "\n")
    print("D5_VERIFY_OK")
    print("genus<=18 total", len(sgs), "counts", counts)
    print("d>2ell violations", len(d_le_2ell_violations), "min", min_viol[:6])
    print("AP total/non-elem/elem", ap_count, ap_nonelem_count, ap_elem_count)
    print("AP non-elem violations", len(ap_non_elem_violations),
          "AP elem violations", len(ap_elem_violations))
    print("certificate", out)
    print("cert sha256", sha256_file(out))


if __name__ == "__main__":
    main()
