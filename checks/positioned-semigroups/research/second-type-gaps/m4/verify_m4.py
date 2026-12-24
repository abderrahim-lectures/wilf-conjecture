#!/usr/bin/env python3
"""Exact verifier for direction d3 (member m4): necessary conditions for a
Wilf-negative numerical semigroup via W=(e-2)*ell-d, d=2*A_gp+eps and the
completion identity W = rho - q*(m-e) + e*(ell-q).

All assertions use exact Python integers only; no floating point and no
fractions are used anywhere.  Writes verify_m4_certificate.json and prints
a summary plus the SHA-256 of the canonical certificate.
"""
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import stg_core as sc

OUT = Path(__file__).resolve().parent / "verify_m4_certificate.json"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_identities(st):
    """Identity checks (dq = sum alpha only asserted for q>=2, as in Eliahou Prop 4.5)."""
    bad = sc.check_identities(st)
    if st.get("q", 0) == 1 and "dq=sum alpha" in bad:
        bad = [b for b in bad if b != "dq=sum alpha"]
    return bad


def stats_table(st, keys):
    return {k: st[k] for k in keys}


def build_named_families():
    """Construct the exact named families and return certificate rows."""
    rows = {}

    def add(name, gaps, note=""):
        st = sc.inv_from_gaps(gaps)
        bad = check_identities(st)
        assert not bad, (name, bad)
        row = stats_table(st, ["m", "F", "g", "c", "q", "rho", "ell", "n", "e",
                               "pq", "dq", "d", "A_gp", "eps", "t", "delta", "W0", "W"])
        row["note"] = note
        row["identity_failures"] = bad
        rows[name] = row
        return st

    # Ordinary semigroups {0} U [m,inf)
    for m in (3, 4, 5, 10):
        add(f"ordinary_m{m}", sc.gaps_from_gens_conductor([m], m),
            "ordinary {0} U [m,inf)")
    # EF43 family <m,m+2,m+3> U [3m+2,inf), m>=10
    ef_checks = {}
    for m in (10, 11, 12, 13, 14, 15, 17, 20, 30):
        st = add(f"EF43_m{m}", sc.gaps_from_gens_conductor([m, m + 2, m + 3], 3 * m + 2),
                 "EF43 family <m,m+2,m+3> U [3m+2,inf)")
        expected = dict(c=3 * m + 2, q=4, rho=m - 2, ell=11, n=3, e=m - 6,
                        pq=m - 9, dq=9, d=3 * m - 20, t=m - 6,
                        delta=2 * m - 13, W0=m - 5, W=8 * m - 68)
        for k, v in expected.items():
            assert st[k] == v, ("EF43 formula", m, k, st[k], v)
        ef_checks[str(m)] = True
    rows["_EF43_formula_checks"] = ef_checks
    # Depth-5 family <m,(3m-5)/2,(3m-3)/2> U [5m-5,inf), odd m>=19
    d5_checks = {}
    for m in (19, 21, 23, 25, 29, 31, 41):
        a, b, c = (3 * m - 5) // 2, (3 * m - 3) // 2, 5 * m - 5
        st = add(f"depth5_m{m}", sc.gaps_from_gens_conductor([m, a, b], c),
                 "depth-5 family <m,(3m-5)/2,(3m-3)/2> U [5m-5,inf)")
        expected = dict(c=5 * m - 5, q=5, rho=5, ell=23, n=3, e=m - 12,
                        pq=m - 15, dq=15, d=5 * m - 51, t=m - 10,
                        delta=4 * m - 40, W0=-1, W=18 * m - 271)
        for k, v in expected.items():
            assert st[k] == v, ("depth5 formula", m, k, st[k], v)
        d5_checks[str(m)] = True
    rows["_depth5_formula_checks"] = d5_checks
    # Prompt's variant (3m-1)/2: distinguishes it from the true W0=-1 family
    stv = add("depth5_prompt_variant_m19", sc.gaps_from_gens_conductor([19, 26, 28], 90),
              "prompt variant <19,26,(3m-1)/2=28> U [90,inf): W0=14, not -1")
    assert stv["W0"] == 14 and stv["W"] == 140
    # Near-misses and special examples
    add("nearmiss_14_22_23_56", sc.gaps_from_gens_conductor([14, 22, 23], 56),
        "q=4 concentrated n=3 near-miss; W0=-1, W=35")
    st = rows["nearmiss_14_22_23_56"]
    assert (st["q"], st["ell"], st["d"], st["W0"], st["W"]) == (4, 13, 30, -1, 35)
    add("nearmiss_60_91_94_98_240", sc.gaps_from_gens_conductor([60, 91, 94, 98], 240),
        "genus-221 q=4 concentrated n=4 near-miss; W0=-4, W=596")
    st = rows["nearmiss_60_91_94_98_240"]
    assert (st["g"], st["q"], st["ell"], st["d"], st["W0"], st["W"]) == (221, 4, 19, 202, -4, 596)
    add("depth5_5_7_24", sc.gaps_from_gens_conductor([5, 7], 24),
        "depth-5 <5,7>_24; W0=0, W0-rho=-1, W=0")
    st = rows["depth5_5_7_24"]
    assert (st["q"], st["rho"], st["ell"], st["W0"], st["W"]) == (5, 1, 12, 0, 0)
    add("cm_14_36_37_98", sc.gaps_from_gens_conductor([14, 36, 37], 98),
        "CM tangent-cone example; W0=-1, W=63")
    st = rows["cm_14_36_37_98"]
    assert (st["q"], st["ell"], st["W0"], st["W"]) == (7, 23, -1, 63)
    add("q20n3_2000_2239_2240_38380",
        sc.gaps_from_gens_conductor([2000, 2239, 2240], 38380),
        "strong-concentrated-Phi witness (20,3)")
    st = rows["q20n3_2000_2239_2240_38380"]
    assert (st["q"], st["rho"], st["n"], st["W0"], st["W"]) == (20, 1620, 3, 1414, 2133594)
    # Actual semigroup in the residual cell (q,|L|)=(4,34) with d>2|L|
    A = [1501, 1502, 1505, 1517, 1565]
    sums3 = {}
    for i in range(5):
        for j in range(i, 5):
            for k in range(j, 5):
                s = A[i] + A[j] + A[k]
                sums3[s] = sums3.get(s, 0) + 1
    assert len(sums3) == 35 and all(v == 1 for v in sums3.values())
    st_res = add("residual_cell_4_34_actual",
                 sc.gaps_from_gens_conductor([1000] + A, 4000),
                 "actual semigroup q=4, |L|=34, d=3932>2|L|=68, W=28334>0")
    assert st_res["q"] == 4 and st_res["ell"] == 34 and st_res["W"] > 0
    assert st_res["d"] > 2 * st_res["ell"]
    rows["_residual_cell_4_34_d_gt_2ell"] = {
        "m": 1000, "gens": [1000] + A, "c": 4000, "ell": 34, "d": st_res["d"],
        "W": st_res["W"], "W0": st_res["W0"], "distinct_3_sums": len(sums3),
    }
    # Recorded Bacher / q20 arithmetic consistency (not re-derived from Apéry)
    bacher = {
        "Bacher_18_10": dict(m=105046700315, c=1890840605670, q=18, ell=3363140,
                             n=10, pq=105046700315 - 2042975, dq=2042975,
                             W0=-3142150, W=353277998079473330),
        "Bacher_78_5": dict(m=29181738, c=2276175564, q=78, ell=20777601,
                            n=5, pq=27828463, dq=1353275, W0=-1667445,
                            W=578206528369704),
    }
    bacher_out = {}
    for name, r in bacher.items():
        rho = r["q"] * r["m"] - r["c"]
        e = r["n"] + r["pq"]
        d = r["c"] - 2 * r["ell"]
        eps = r["c"] % 2
        Agp = (d - eps) // 2
        assert rho == 0
        assert 2 * Agp + eps == d and Agp >= 0
        assert r["W"] == e * r["ell"] - r["c"]
        assert r["W"] == (e - 2) * r["ell"] - d
        assert r["W"] == r["W0"] + r["pq"] * (r["ell"] - r["q"])
        assert r["W0"] == r["n"] * r["ell"] - r["q"] * r["dq"] + rho
        assert d > 2 * r["ell"] and r["W"] > 0
        bacher_out[name] = dict(r, rho=rho, e=e, d=d, A_gp=Agp, eps=eps,
                                d_gt_2ell=(d > 2 * r["ell"]),
                                consistency="recorded invariants checked by exact identities; "
                                            "semigroup not re-enumerated from Apéry here")
    rows["_bacher_recorded_consistency"] = bacher_out
    return rows


def main():
    cert = {}
    # ------------------------------------------------------------------
    # 1. Exact enumeration genus <= 16 and all identities
    # ------------------------------------------------------------------
    max_g = 16
    levels = sc.enumerate_by_genus(max_g)
    counts = [len(levels[g]) for g in range(max_g + 1)]
    expected_counts = [1, 1, 2, 4, 7, 12, 23, 39, 67, 118, 204, 343, 592,
                       1001, 1693, 2857, 4806]
    assert counts == expected_counts, (counts, expected_counts)
    cert["genus_counts_0_16"] = counts
    cert["genus_le_8_total"] = sum(counts[:9])
    assert cert["genus_le_8_total"] == 156
    all_rows = []
    id_fail = 0
    total_non_N = 0
    Wneg = 0
    W0neg = 0
    fails_d2 = []
    AP_count = 0
    AP_bad = 0
    q_le3_count = 0
    q_le3_bad = 0
    e_le4_count = 0
    e_le4_bad = 0
    e2_count = e3_count = e4_count = 0
    e2_bad = e3_bad = e4_bad = 0
    ell_eq_q_count = 0
    ell_eq_q_bad = 0
    n_eq_1_count = 0
    n_eq_1_bad = 0
    e_eq_m_count = 0
    e_eq_m_bad = 0
    e_ge_m_count = 0
    e_ge_m_bad = 0
    d_le_2ell_count = 0
    d_le_2ell_Wbad = 0
    parity_count = 0
    parity_bad = 0
    for g in range(max_g + 1):
        for G in levels[g]:
            st = sc.inv_from_gaps(G)
            if st["N"]:
                continue
            total_non_N += 1
            bad = check_identities(st)
            if bad:
                id_fail += 1
                print("IDENTITY FAILURE", G, bad)
            # parity of d and c
            parity_count += 1
            if (st["d"] - st["c"]) % 2 != 0:
                parity_bad += 1
            if st["W"] < 0:
                Wneg += 1
            if st["W0"] < 0:
                W0neg += 1
            # AP test
            Gs = set(G)
            F, m = st["F"], st["m"]
            is_ap = all((F + m + 1 - x) not in Gs for x in Gs)
            if is_ap:
                AP_count += 1
                # exact AP assertions: m+1 in S, Lemma34, Prop36, W>=0, d<=(e-2)ell
                prop_ok = ((m + 1) not in Gs) and (2 * st["g"] == st["c"] + st["d"])
                prop_ok = prop_ok and (st["d"] <= m - 1)
                prop_ok = prop_ok and (st["W"] >= 0)
                prop_ok = prop_ok and (st["d"] <= (st["e"] - 2) * st["ell"])
                if not prop_ok:
                    AP_bad += 1
            # d <= 2 ell failures (task-2 type check)
            if st["d"] > 2 * st["ell"]:
                fails_d2.append((st["g"], st["c"], st["m"], st["e"], st["ell"],
                                 st["d"], st["W"], st["q"], st["n"], st["pq"]))
            if st["d"] <= 2 * st["ell"]:
                d_le_2ell_count += 1
                if st["W"] < 0:
                    d_le_2ell_Wbad += 1
            # q <= 3
            if st["q"] <= 3:
                q_le3_count += 1
                if not (st["W0"] >= 0 and st["W"] >= 0):
                    q_le3_bad += 1
            # e <= 4 and individual
            if st["e"] <= 4:
                e_le4_count += 1
                if not (st["W"] >= 0 and st["d"] <= (st["e"] - 2) * st["ell"]):
                    e_le4_bad += 1
            if st["e"] == 2:
                e2_count += 1
                if st["d"] != 0:
                    e2_bad += 1
            if st["e"] == 3:
                e3_count += 1
                if not (st["d"] <= st["ell"] and st["W"] >= 0):
                    e3_bad += 1
            if st["e"] == 4:
                e4_count += 1
                if not (st["d"] <= 2 * st["ell"] and st["W"] >= 0):
                    e4_bad += 1
            # ell = q lemma
            if st["ell"] == st["q"]:
                ell_eq_q_count += 1
                ok = (st["e"] == st["m"] and st["W"] == st["rho"]
                      and st["alpha"][0] == 1
                      and all(a == 0 for a in st["alpha"][1:]))
                if st["q"] >= 2:
                    ok = ok and st["n"] == 1 and st["pq"] == st["m"] - 1 and st["dq"] == 1
                else:
                    ok = ok and st["n"] == 0 and st["pq"] == st["m"] and st["dq"] == 0
                if not ok:
                    ell_eq_q_bad += 1
            # n = 1 lemma
            if st["n"] == 1:
                n_eq_1_count += 1
                if not (st["ell"] == st["q"] and st["W"] == st["rho"]):
                    n_eq_1_bad += 1
            # e = m and e >= m
            tau = st["ell"] - st["q"]
            if st["e"] == st["m"]:
                e_eq_m_count += 1
                if st["W"] != st["rho"] + st["m"] * tau:
                    e_eq_m_bad += 1
            if st["e"] >= st["m"]:
                e_ge_m_count += 1
                if st["W"] < 0:
                    e_ge_m_bad += 1

    cert["identities_checked_semigroups"] = total_non_N
    cert["identity_failures"] = id_fail
    cert["parity_d_eq_c_mod2_failures"] = parity_bad
    cert["W_negative_count"] = Wneg
    cert["W0_negative_count"] = W0neg
    cert["AP_count_genus_le_16"] = AP_count
    cert["AP_property_failures"] = AP_bad
    cert["q_le_3_count"] = q_le3_count
    cert["q_le_3_W0_or_W_negative"] = q_le3_bad
    cert["e_le_4_count"] = e_le4_count
    cert["e_le_4_failures"] = e_le4_bad
    cert["e2_count_d_failures"] = [e2_count, e2_bad]
    cert["e3_count_failures"] = [e3_count, e3_bad]
    cert["e4_count_failures"] = [e4_count, e4_bad]
    cert["ell_eq_q_count_failures"] = [ell_eq_q_count, ell_eq_q_bad]
    cert["n_eq_1_count_failures"] = [n_eq_1_count, n_eq_1_bad]
    cert["e_eq_m_count_failures"] = [e_eq_m_count, e_eq_m_bad]
    cert["e_ge_m_count_Wneg"] = [e_ge_m_count, e_ge_m_bad]
    cert["d_le_2ell_count_Wneg"] = [d_le_2ell_count, d_le_2ell_Wbad]

    # ------------------------------------------------------------------
    # 2. Smallest counterexample to d <= 2*ell (genus then conductor)
    # ------------------------------------------------------------------
    fails_d2.sort(key=lambda r: (r[0], r[1]))
    cert["d_gt_2ell_failures_count_genus_le_16"] = len(fails_d2)
    cert["d_gt_2ell_failures_genus_le_8"] = [list(r) for r in fails_d2 if r[0] <= 8]
    smallest = fails_d2[0]
    cert["smallest_d_gt_2ell"] = dict(
        genus=smallest[0], conductor=smallest[1], multiplicity=smallest[2],
        e=smallest[3], ell=smallest[4], d=smallest[5], W=smallest[6],
        q=smallest[7], n=smallest[8], pq=smallest[9],
        gaps=list(next(G for G in levels[smallest[0]] if len(G) == smallest[0]
                       and sc.inv_from_gaps(G)["c"] == smallest[1]
                       and sc.inv_from_gaps(G)["m"] == smallest[2]
                       and sc.inv_from_gaps(G)["d"] == smallest[5])),
    )
    assert (smallest[0], smallest[1], smallest[2], smallest[4], smallest[5], smallest[6]) == (4, 5, 5, 1, 3, 0)
    positives = {
        "ordinary_m3": sc.inv_from_gaps(sc.gaps_from_gens_conductor([3], 3)),
        "ordinary_m4": sc.inv_from_gaps(sc.gaps_from_gens_conductor([4], 4)),
        "3_4": sc.inv_from_gaps(sc.gaps_from_gens_conductor([3, 4], 6)),
        "4_6_7": sc.inv_from_gaps(sc.gaps_from_gens_conductor([4, 6, 7], 10)),
        "5_7_24": sc.inv_from_gaps(sc.gaps_from_gens_conductor([5, 7], 24)),
    }
    cert["d_le_2ell_positive_controls"] = {
        k: dict(m=st["m"], c=st["c"], ell=st["ell"], d=st["d"],
                holds=(st["d"] <= 2 * st["ell"]), W=st["W"])
        for k, st in positives.items()
    }
    assert all(st["d"] <= 2 * st["ell"] for st in positives.values())

    # ------------------------------------------------------------------
    # 3. Pure-integer algebra check of the normal forms / equivalences
    # ------------------------------------------------------------------
    alg_checked = 0
    for q in range(1, 9):
        for tau in range(0, 8):
            ell = q + tau
            for n in range(0, 5):
                for pq in range(0, 5):
                    e = n + pq
                    for D in range(1, 8):
                        m = e + D
                        for rho in range(0, 7):
                            c = q * m - rho
                            d = c - 2 * ell
                            W = e * ell - c
                            W0 = n * ell - q * (m - pq) + rho
                            assert W == (e - 2) * ell - d
                            assert W == W0 + pq * (ell - q)
                            assert W == ell * pq - (c - n * ell)
                            assert W == rho - q * D + e * tau
                            assert W0 == rho - q * D + n * tau
                            assert q * W == ell * W0 - (ell - q) * (n * ell - c)
                            assert (W < 0) == (d > (e - 2) * ell)
                            assert (W < 0) == (ell * pq < c - n * ell)
                            assert ((W < 0) == (rho - q * D + e * tau < 0))
                            assert ((W < 0) and (W0 < 0) and (pq * tau < -W0)) or not (W < 0)
                            alg_checked += 1
    cert["integer_algebra_tuples_checked"] = alg_checked

    # ------------------------------------------------------------------
    # 4. Named families / near-misses / residual-cell example
    # ------------------------------------------------------------------
    cert["named_family_table"] = build_named_families()

    # ------------------------------------------------------------------
    # 5. Residual frontier cells: scalar necessary bounds
    # ------------------------------------------------------------------
    from math import comb

    def Phi(q, n):
        return n * n - comb(n + q - 2, q - 1)

    frontier = {}
    for q, ell in [(4, 34), (5, 39), (6, 42), (7, 43)]:
        tau = ell - q
        m_lb = (5 * ell) // q + 1
        D_lb = (5 * tau) // q + 1
        pq_caps = {}
        for n in range(5, 14):
            phi = Phi(q, n)
            cap = -phi - 1
            pq_caps[n] = dict(Phi_q_n=phi, cap=-phi - 1,
                              pq_max=(cap // tau if tau > 0 else None))
        # relaxed feasible tuple satisfying e>=5,n>=5,e<m/3,W<0,W0>=Phi_q(n)
        n0 = 5
        e0 = 5
        D0 = (e0 * tau) // q + 1
        m0 = e0 + D0
        rho0 = 0
        c0 = q * m0 - rho0
        d0 = c0 - 2 * ell
        W0_val = rho0 - q * D0 + e0 * tau
        W_val = rho0 - q * D0 + e0 * tau
        W0_form = n0 * tau - q * D0 + rho0
        assert W0_val == W0_form == W_val
        assert W0_val >= Phi(q, n0)
        assert 3 * e0 < m0
        assert d0 >= 3 * ell + 1
        assert m0 >= m_lb
        frontier[f"({q},{ell})"] = dict(
            q=q, ell=ell, tau=tau,
            m_lower_bound_from_e_ge_5=m_lb,
            D_lower_bound_from_e_ge_5=D_lb,
            p_q_tau_lea_negPhi_caps=pq_caps,
            relaxed_tuple_consistent_with_scalar_nec=dict(
                n=n0, pq=0, e=e0, D=D0, m=m0, rho=rho0, c=c0, d=d0,
                W=W_val, W0=W0_val, Phi_q_n=Phi(q, n0),
                d_gt_2ell=(d0 > 2 * ell)),
        )
    cert["frontier_cells_scalar_necessary_bounds"] = frontier

    # ------------------------------------------------------------------
    # Write canonical certificate
    # ------------------------------------------------------------------
    text = json.dumps(cert, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    cert["sha256_canonical_without_self_field"] = digest
    # note: this hash is of the certificate without the hash field itself
    OUT.write_text(json.dumps(cert, sort_keys=True, indent=1) + "\n")
    print("=== verify_m4.py summary ===")
    print("genus counts 0..16:", counts)
    print("genus<=8 total:", cert["genus_le_8_total"])
    print("semigroups genus<=16 (non-N):", total_non_N)
    print("identity failures:", id_fail, " parity failures:", parity_bad)
    print("AP count genus<=16:", AP_count, " AP failures:", AP_bad)
    print("W<0 count genus<=16:", Wneg, " W0<0 count:", W0neg)
    print("q<=3 count/failures:", q_le3_count, q_le3_bad)
    print("e<=4 count/failures:", e_le4_count, e_le4_bad)
    print("e=2 count/d!=0:", e2_count, e2_bad)
    print("e=3 count/(d>ell or W<0):", e3_count, e3_bad)
    print("e=4 count/(d>2ell or W<0):", e4_count, e4_bad)
    print("ell=q count/failures:", ell_eq_q_count, ell_eq_q_bad)
    print("n=1 count/failures:", n_eq_1_count, n_eq_1_bad)
    print("e=m count/W!=rho+m*tau:", e_eq_m_count, e_eq_m_bad)
    print("e>=m count/W<0:", e_ge_m_count, e_ge_m_bad)
    print("d<=2ell count/W<0:", d_le_2ell_count, d_le_2ell_Wbad)
    print("d>2ell failures genus<=16:", len(fails_d2),
          " genus<=8:", len(cert["d_gt_2ell_failures_genus_le_8"]))
    print("smallest d>2ell:", {k: cert["smallest_d_gt_2ell"][k]
                                for k in ["genus", "conductor", "multiplicity", "ell", "d", "W", "gaps"]})
    print("integer algebra tuples checked:", alg_checked)
    print("named families:", [k for k in cert["named_family_table"] if not k.startswith("_")])
    print("residual cell (4,34) actual semigroup:",
          cert["named_family_table"]["_residual_cell_4_34_d_gt_2ell"])
    print("bacher consistency:", {k: {kk: vv for kk, vv in v.items()
                                      if kk in ("rho", "e", "d", "A_gp", "eps", "d_gt_2ell")}
                                  for k, v in cert["named_family_table"]["_bacher_recorded_consistency"].items()})
    print("frontier cells:", list(frontier.keys()))
    print("certificate:", OUT)
    print("canonical sha256:", digest)
    print("file sha256:", sha256_file(OUT))


if __name__ == "__main__":
    main()
