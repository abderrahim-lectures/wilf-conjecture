#!/usr/bin/env python3
"""Exact verifier for the new results of Paper 15 v22.

Checks the shipped certificates, summaries and shard outputs for:
  - the cell (6,42) exclusion (m7): certificate counts, feasible lists,
    canonical search rows and node total;
  - the direct Kunz cells (7,39) and (8,39) and the (9,39) partial wall (m2);
  - the K=7 p4=6..25 wall, the K=13 partial walls and the recovered wall log;
  - the n=16 type-I screen and its 82 residual rows;
  - the (4,40) reduction chain and partial search wall;
  - the updated K=12 forced-both and non-forced walls;
  - the general top-heavy audit and the delta minimum.

All checks use exact Python integers and SHA-256 only.
"""
import glob
import gzip
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PKG = ROOT / "research" / "topheavy-beyond-12"
ULT = ROOT / ".ultramath" / "smy1s4cae"


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def lines(p):
    op = gzip.open if str(p).endswith(".gz") else open
    n = 0
    with op(p, "rt") as f:
        for _ in f:
            n += 1
    return n


def load(p):
    return json.loads(Path(p).read_text())


def check_m7():
    d = ULT / "m7" / "cells" / "q6_L42"
    assert lines(d / "farkas_q6_L42.jsonl.gz") == 329917
    assert sha(d / "farkas_q6_L42.jsonl.gz") == "252a6a4e423ff0c37c3667319d13ab4f50137eff909e5ea21b442a6d9b9e10a1"
    assert lines(d / "sharp_farkas_q6_L42.jsonl.gz") == 75117
    assert sha(d / "sharp_farkas_q6_L42.jsonl.gz") == "4b5a8f8dd75226ad24c253ffe9757ba25d8b3064758f20994ebe9c7c64e9e6f3"
    assert lines(d / "width_farkas_q6_L42.jsonl.gz") == 15065
    assert sha(d / "width_farkas_q6_L42.jsonl.gz") == "79241699299b5172a63bcf64ec49241a355899f44fe13c45959e94749149aae3"
    assert lines(d / "sharp_feasible_q6_L42.txt") == 103729
    assert lines(d / "width_feasible_q6_L42.txt") == 88664
    assert lines(d / "width_fail_q6_L42.txt") == 0
    assert load(d / "width_lp_summary.json")["q6_L42"] == {
        "certified": 15065, "failed": 0, "feasible": 88664, "rows": 103729}
    canon = d / "search_v7_canonical.txt"
    assert sha(canon) == "26274477a0c21541c677c8c4c322f0eb536d851ab3a685fada17d690abf2569c"
    n = 0
    nodes = 0
    for ln in open(canon):
        p = ln.split()
        assert len(p) == 5 and p[2:] == ["0", "0", "0"], ln[:80]
        assert int(p[0]) == n
        n += 1
        nodes += int(p[1])
    assert n == 88664 and nodes == 926330914


def check_m2():
    for q, rows, meta_sha in [
        (7, 4361364, "df6d4b9949ce47c2f50a846eafe139fb5f5b8732026367aaec14404d63cd60b0"),
        (8, 18686322, "e20c4baf52cbe8abea9ac9cf77b386946722f884373272c9352a188aeb606819"),
        (9, 77300080, "02c8ea2afb81b6820a4b698e083e434b12fd06a22e26f3435b0c44307b68a3f8"),
    ]:
        meta = ULT / "m2" / "work" / f"q{q}" / "meta.txt"
        assert sha(meta) == meta_sha, (q, sha(meta))
        txt = meta.read_text().splitlines()
        assert txt[0].split()[0] == f"q={q}" and "m=39" in txt[0]
        assert f"rows={rows}" in txt
    log = (PKG / "recovered" / "verify_recovered_full.log").read_text()
    assert "M2 q=7 m=39 COMPLETE-EXCLUDED rows=4361364 nodes=2123649935 shards=9 leaves=valid=found=0" in log
    assert "M2 q=8 m=39 COMPLETE-EXCLUDED rows=18686322 nodes=6235129936 shards=38 leaves=valid=found=0" in log
    assert "M2 q=9 m=39 PARTIAL-WALL prefix_shards=68/155 rows=34000000 nodes=4191919112 residual_rows=43300080" in log


def check_m8_and_k12n():
    sh = sorted(glob.glob(str(ULT / "m8" / "K12_forced" / "outputs" / "shards" / "shard_*_of_48.txt")))
    assert len(sh) == 48
    n = 0
    nodes = 0
    for f in sh:
        for ln in open(f):
            assert ln.startswith("CASE12 ")
            assert "leaves=0 found=0" in ln
            m = re.search(r"nodes=(\d+)", ln)
            assert m
            n += 1
            nodes += int(m.group(1))
    assert n == 106675 and nodes == 75898331
    log = (PKG / "recovered" / "verify_recovered_full.log").read_text()
    assert "M8 K12-FORCED PARTIAL-WALL unique_completed=106675/116858 residual=10183 nodes=75898331" in log

    k = PKG / "K12_nonforced_resume"
    c = load(k / "logs" / "k12_nonforced_certificate.json")
    assert (c["total_cases"], c["unique_completed"], c["nodes"], c["residual"]) == (348219, 267455, 58924788, 80764)
    assert (c["found"], c["leaves"], c["capped"]) == (0, 0, 0)
    assert c["canonical_case_order_sha256"] == "153a6f19e7e311779cab824387488f1af9d6f743d973e0c8051108ea9ce1a206"
    assert len(c["shards"]) == 32
    assert sum(s["done"] for s in c["shards"]) == 267455
    assert sum(s["nodes"] for s in c["shards"]) == 58924788
    assert sum(s["residual"] for s in c["shards"]) == 80764
    n = 0
    nodes = 0
    for s in c["shards"]:
        f = k / "outputs" / "nonforced_shards" / f"shard_{s['shard']:02d}_of_32.txt"
        assert sha(f) == s["sha256"], s["shard"]
        for ln in open(f):
            assert ln.startswith("CASE12 ") and "leaves=0 found=0" in ln
            m = re.search(r"nodes=(\d+)", ln)
            assert m
            n += 1
            nodes += int(m.group(1))
    assert n == 267455 and nodes == 58924788


def check_k7_k13():
    k7 = (PKG / "D_m6_K7_K13" / "k7" / "logs" / "verify_p4_ext.log").read_text()
    assert "K7 p4=6..25 complete: cases=560 nodes=439353165 leaves=0 found=0" in k7
    assert "control p4=5: 28/28 cases reproduce accepted per-case nodes/leaves/found (13105080 nodes)" in k7
    c = load(PKG / "D_m6_K7_K13" / "k13_search" / "logs" / "k13_search_certificate.json")
    exp = {
        "forced": (266204, 95622, 2606555, 170582, "a8441b769d5c85849d372551fd9a95b59d7f559d7c1d561bf2f1594d7be52449"),
        "nonforced": (869973, 1882, 610057, 868091, "ea6e514621e89314c75cca3718d2c2dfa77ed3892aa02c4b75ddea196a653b2f"),
    }
    for kind, (tot, done, nodes, resid, canon) in exp.items():
        x = c[kind]
        assert (x["total_cases"], x["unique_completed"], x["nodes"], x["residual"]) == (tot, done, nodes, resid)
        assert (x["found"], x["leaves"]) == (0, 0)
        assert x["canonical_case_order_sha256"] == canon
        assert len(x["shards"]) == 64
        assert sum(s["done"] for s in x["shards"]) == done
        assert sum(s["nodes"] for s in x["shards"]) == nodes


def check_q4():
    e = load(PKG / "D_q4_L40" / "data" / "expected.json")
    assert (e["full_rows"], e["keys"], e["lp_certs"], e["lp_surv_rows"]) == (13221060, 99576, 98651, 14132)
    assert (e["sharp_certs"], e["sharp_feas"], e["width_certs"], e["width_feas"]) == (6066, 8066, 4723, 3343)
    assert (e["search_rows"], e["search_completed_rows"], e["search_nodes"]) == (3343, 3303, 15383778308)
    assert e["full_sha"] == "af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2"
    assert e["search_partial_sha"] == "95e9ee10ee10455a7242f3509298ff9de0703108a35edbddc8b30f0eb5ed0435"
    assert e["search_state"] == "partial" and e["search_rows"] - e["search_completed_rows"] == 40
    sh = sorted(glob.glob(str(PKG / "D_q4_L40" / "results" / "search_shards" / "*")))
    assert len(sh) == 83
    n = 0
    nodes = 0
    for f in sh:
        for ln in open(f):
            m = re.match(r"ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)", ln)
            if m:
                assert m.group(3) == m.group(4) == m.group(5) == "0"
                n += 1
                nodes += int(m.group(2))
    assert n == 3303 and nodes == 15383778308


def check_n16():
    t = PKG / "D_typeI_n16"
    txt = (t / "logs" / "verify_n16_out.txt").read_text()
    assert "screen_orig=495300413" in txt
    assert "screen_survivors=15668" in txt
    assert "PARTITION P1_nosol=4865 P2_basic_killed=10659 P3_refined_killed=62 P4_candidates=82 total=15668" in txt
    assert "VERIFY_N16 PASSED" in txt
    assert lines(t / "data" / "survivors_n16_merged.txt") - 1 == 15668
    assert lines(t / "data" / "residual_candidates_82.txt") - 1 == 82


def check_general():
    g = PKG / "D_general_topheavy" / "work"
    d = load(g / "controls_summary.json")
    assert (d["total_valid_kunz"], d["invariants_count"], d["topheavy_q4plus_count"]) == (106985, 106978, 50578)
    assert (d["criterion_positive_count_allq"], d["criterion_positive_topheavy_q4plus"]) == (98, 98)
    assert d["N1_box_count"] == 0 and d["criterion_positive_N1_count"] == 0
    assert d["box_A"]["sha256"] == "576f047e358033c92786877ed7189e0f9d6f8a1e2c3bd09fc17d174075703cb7"
    assert d["box_B"]["sha256"] == "a22975260c1db743b5ce8b0fabd7fb3854e2ccbd2311056e31f3f2f99f5460d6"
    v = d["refuted_candidate_violations"]
    assert (d["condition_violations"]["D0_ge_1"], v["alphaq_le_alpha1"], v["pq_ge1"],
            v["delta_ge_qminus3"], v["criterion_implies_W0neg"]) == (36782, 47960, 21980, 1852, 98)
    r = d["random_sample"]
    assert (r["tested"], r["topheavy"], r["N1"], r["crit_pos"], r["crit_pos_N1"]) == (1200, 1200, 829, 88, 0)
    dp = load(g / "delta_sharpness.json")["dp"]
    assert len(dp) == 27
    for q in range(4, 31):
        assert dp[str(q)]["min_cost"] == q // 2 - 1, (q, dp[str(q)])
    p62 = load(g / "prop62_summary.json")["runs"]
    assert "subsets=46376" in p62["q4_A4_all"]["line"] and "realizations=0" in p62["q4_A4_all"]["line"]
    assert "subsets=864501" in p62["q5_A4_all"]["line"] and "realizations=0" in p62["q5_A4_all"]["line"]
    assert "subsets=9691375" in p62["q6_A4_all"]["line"] and "realizations=0" in p62["q6_A4_all"]["line"]
    o = load(g / "obstructions_extra.json")
    assert o["cap24_violations"] == 0 and o["n5_violations"] == 0


def check_recovered_log():
    p = PKG / "recovered" / "verify_recovered_full.log"
    assert sha(p) == "38ecd2385430b91bb1e816250f9683d4991226ba99031e0049a68a6f0b98e899"
    txt = p.read_text()
    assert "M1 (7,43) PARTIAL-WALL shards=109/283 rows=5469000/14104928 residual_rows=8635928 nodes=7641181126" in txt
    assert "M3 (5,39) PARTIAL-WALL completed_chunks=629/26372 rows=13469/39212 nodes=6505200560" in txt
    assert "M10 (10,38) PARTIAL-WALL prefix_shards=223/390 rows=111500000/194586675 nodes=11448121728" in txt
    assert txt.strip().endswith("VERIFY_RECOVERED_PASSED")


def main():
    check_m7()
    check_m2()
    check_m8_and_k12n()
    check_k7_k13()
    check_q4()
    check_n16()
    check_general()
    check_recovered_log()
    print("V22_VERIFY_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
