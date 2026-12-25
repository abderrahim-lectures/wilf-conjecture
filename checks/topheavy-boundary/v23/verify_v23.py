#!/usr/bin/env python3
"""Exact verifier for the new results of Paper 15 v23.

Checks the shipped certificates and summaries for the cells (4,40) and (5,39),
the n=16 type-I exclusion, the K=7 p4=6..36 wall, the updated K=12 non-forced
wall, the direct Kunz walls and the uniform Macaulay inequalities.
"""
import glob, hashlib, json, os, re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PKG = ROOT / "research" / "topheavy-beyond-13"

def load(p):
    return json.loads((PKG / p).read_text())

def main():
    q = load("q4_L40_complete/results/search_certificate_complete.json")
    assert q["complete"] is True and q["leaves"] == q["valid"] == q["found"] == 0
    assert q["total_nodes"] == 20729644137
    assert q["row28_branch_decomposition"] == {
        "branch_json_sha256": "a709ffafff3c7d6be70655fc6c15a98e0f04575e491923effa73de0b00747505",
        "branches": 49, "exact_match": True, "nodes_sum": 3216434425}
    assert q["canonical_row_sha256"] == "32a22f1ad773bad936097fac21fa8d76670954afb3227d55d49db1432ee32482"
    assert q["canonical_full_log_sha256"] == "8dfd442dd65c2de42c52fab286570ee31f476e0fe08176c41cfc5581939a3676"
    assert q["pins"]["full_rows"] == 13221060
    assert q["pins"]["full_sha"] == "af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2"

    comb = (PKG / "q5_L39_combined_check.log").read_text()
    assert "combined 26372 chunks 39212 rows 9381021753 nodes canonical 91dc52ea13630ceabc37ab6706553c75bcbbfa6c69cf2bb2c6b3ae1a7074f781" in comb
    assert "Q5_L39_COMPLETE_SEARCH_INDEPENDENT_CHECK_PASSED" in comb

    m1 = load("m1_uniform_inequalities/out/controls.json")["box"]
    assert (m1["total_valid_kunz"], m1["invariants_qge2"], m1["topheavy_qge4"]) == (106985, 106978, 50578)
    assert (m1["dual_checks"], m1["dual_bad"]) == (190068, 0)
    rf = load("m1_uniform_inequalities/out/row_filter_counts.json")
    for cell, rows, i3, i4, i5 in [
        ("q4_L40", 13221060, 459352, 4898638, 0),
        ("q5_L39", 17931541, 1330222, 701839, 6403027),
        ("q6_L42", 20073441, 1343709, 983024, 686194),
    ]:
        v = rf[cell]["violations"]
        assert rf[cell]["rows"] == rows
        assert (v["I3"], v["I4"], v["I5"]) == (i3, i4, i5), cell
    assert rf["q4_L40"]["union_violations"] == 4902726

    m2 = load("m2_m39/results/certificate.json")
    assert m2["cells"]["q7"]["rows"] == 4361364 and m2["cells"]["q7"]["shards"] == 9
    assert m2["cells"]["q8"]["rows"] == 18686322 and m2["cells"]["q8"]["shards"] == 38
    assert m2["cells"]["q9"]["rows"] == 77300080 and m2["cells"]["q9"]["shards"] == 155
    w9 = m2["cells"]["q9"]["final_exact_wall"]
    assert "79/155" in m2["cells"]["q9"]["status"]

    m4 = load("m4_typeI_K7/logs/shave82_certificate.json")["summary"]
    assert (m4["residual_rows"], m4["nonpositive_configs"], m4["single_shave"],
            m4["structural"], m4["m0zero_collision_or_sat"]) == (82, 172, 156, 11, 5)
    assert m4["residual_sha"] == "8762fda6b02fe808c487ae91209c642e4fa8e23c3eaaf5c74793aefc440cc060"

    m5 = load("m5_q10_m38/cert_final_wall.json")["combined_wall"]
    assert m5["exclusion_claimed"] is False and m5["found"] == m5["leaves"] == m5["valid"] == 0
    cs = m5["completed_set"]
    assert (cs["count"], cs["rows"], cs["nodes"]) == (307, 153500000, 19894923512)
    cp = m5["contiguous_prefix"]
    assert (cp["count"], cp["rows"], cp["nodes"]) == (305, 152500000, 19650015197)
    assert cp["canonical_log_sha"] == "60383401a8a184e199129f09e488631a8d6f2b059505412bf2a9b716396ab137"
    assert m5["residual_shards_after_prefix"] == 85 and m5["residual_rows_after_prefix"] == 42086675

    m6 = load("m6_q6_L42_audit/saved/RESULT.json")["counts"]
    assert (m6["necessary_rows"], m6["coarse_farkas_certs"], m6["sharp_farkas_certs"],
            m6["width_farkas_certs"], m6["search_nodes"]) == (20073441, 329917, 75117, 15065, 926330914)

    m7 = load("m7_K12_nonforced/K12_nonforced_resume/myaudit/state_latest.json")
    assert (m7["completed"], m7["residual"], m7["nodes"], m7["capped_in_outputs"]) == (279078, 69141, 60394208, 0)
    assert m7["canonical_sha256"] == "699631c4576a65a3997e01a8a2e0c38fe42e0dd133f95abe81ccaaddb18868b0"

    k12 = load("K12_forced_update/logs/k12_forced_update_certificate.json")
    assert (k12["unique_completed"], k12["residual"], k12["nodes"]) == (106675, 10183, 75898331)
    assert k12["canonical_case_order_sha256"] == "8f200f7717421ec27ba9b278958d61b299e1c5b40464b0ddb36c7054a3b6471a"

    ex = load("m8_q4_L40_K12/data/expected.json")
    assert (ex["full_rows"], ex["full_sha"]) == (13221060, "af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2")
    assert ex["search_completed_shards"] == 83 and ex["search_rows"] == 3343
    man = load("m8_q4_L40_K12/results/search_shards_manifest.json")
    assert len(man) == 83

    print("V23_VERIFY_PASSED")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
