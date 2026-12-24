#!/usr/bin/env python3
"""Exact verifier for the new results of Paper 15 v21.

Checks the shipped certificates and shard outputs for the depth-four cells
(4,34)..(4,39), the K=6 and K=8 completions, the K=7 p4 wall and the K=12
data audit and search walls. All checks use integer arithmetic and SHA-256.
"""
import hashlib, json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PKG = ROOT / "research" / "topheavy-beyond-11"

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def load(p):
    return json.loads((PKG / p).read_text())

def check_cell(folder, rows, nodes, canon):
    base = PKG / folder / "results"
    d = json.loads((base / "search_summary.json").read_text())
    assert d["q"] == 4 and d["rows"] == rows, (folder, d["rows"])
    t = d["totals"]
    assert t["found"] == t["leaves"] == t["valid"] == 0, (folder, t)
    assert t["nodes"] == nodes, (folder, t["nodes"])
    assert sum(s["nodes"] for s in d["shards"]) == nodes
    assert d["canonical_sha256"] == canon
    assert sha(base / d["canonical"]) == canon
    for s in d["shards"]:
        assert s["found"] == s["leaves"] == s["valid"] == 0
        f = base / "search_shards" / s["file"]
        assert f.is_file() and sha(f) == s["sha256"], (folder, s["file"])

def main():
    cells = [
        ("D1_q4_L34", 870, 245132488, "d6481dbef1ec4fdfcb67f2b8cd51e180aaa616fae7d4196b7023395407234442"),
        ("D8_q4_L35", 1138, 429467206, "3df252442aad8efa1436aa99afa0e867a7be34fc6ce183cde28cf2cf022de2ce"),
        ("D8_q4_L36", 1481, 1092130704, "9cfaa79bbe4c011ec810da32b444a77324ae662646536fd1b2b24064d567e503"),
        ("D8_q4_L37", 1853, 1974246978, "7c5cb1844d9924af03eb53fd72aaa4872b792dd51f638eae77454072ba12ee1c"),
        ("D8_q4_L38", 2207, 3537726511, "70c9d7034b2ccfe0e3a774f5bf76b9e42d211a3ae1520a640ecb8bc5691db58d"),
        ("D8_q4_L39", 2733, 8049151322, "eaea79d9be036db6c3d532d2624f7fd0b726132de419a10b06f7d9d0464a34d8"),
    ]
    for c in cells:
        check_cell(*c)

    k6 = load("K6_general/outputs/verify_certificate.json")
    assert (k6["K"], k6["aux_solutions"], k6["signature_count"], k6["forced_both"], k6["nonforced"]) == (6, 12510, 61, 27, 34)
    assert (k6["nonforced_range_cases"], k6["nonforced_range_sigs"], k6["search_cases"], k6["search_nodes"]) == (272, 28, 272, 621)
    assert k6["search_found"] == k6["search_leaves"] == k6["search_capped"] == 0
    assert k6["canonical_output_sha256"] == "951b473363556261caaf65d5224abc3a1410e1123b3aa321ab281090d4ac4429"
    assert len(list((PKG / "K6_general/outputs/nonforced_shards").glob("shard_*_of_8.txt"))) == 8

    k8 = load("K8_189/outputs/k8_189_summary.json")
    assert (k8["total_cases"], k8["total_nodes"], k8["unique_keys"], k8["nshards"]) == (3968, 33195, 3968, 32)
    assert k8["found_total"] == k8["leaves_total"] == k8["capped"] == 0
    assert k8["p4_cases"] == {"0": 3932, "1": 36}
    assert k8["canonical_sha256"] == "b266af75d4c84aba3f867cebc1e6eac8c20cd3e9be0f09aa696004a65cef095c"
    assert sha(PKG / "K8_189" / k8["canonical_file"]) == k8["canonical_sha256"]
    for name, st in k8["shard_stats"].items():
        f = PKG / "K8_189/outputs" / name
        assert f.is_file() and sha(f) == st["sha256"], name

    k7 = load("K7_p4ge2/outputs/verification_summary.json")
    assert k7["signatures"] == [[0, 26, 71], [1, 25, 71], [2, 27, 76], [2, 27, 77]]
    assert (k7["p4_2_to_5_total_cases"], k7["p4_2_to_5_complete_cases"], k7["p4_2_to_5_unique_cases"]) == (112, 112, 112)
    assert (k7["p4_2_to_5_total_nodes"], k7["p4_2_to_5_found"], k7["p4_2_to_5_leaves"], k7["p4_2_to_5_capped"]) == (48973970, 0, 0, 0)
    assert sum(k7["nodes_by_p4"].values()) == sum(k7["nodes_by_p4"][str(i)] for i in (1, 2, 3, 4, 5))

    k12f = load("K12_forced/logs/k12_forced_certificate.json")
    assert (k12f["total_cases"], k12f["unique_completed"], k12f["residual"], k12f["nodes"]) == (116858, 104845, 12013, 64660040)
    assert k12f["found"] == k12f["leaves"] == k12f["capped"] == k12f["duplicates"] == k12f["foreign"] == 0
    assert k12f["canonical_case_order_sha256"] == "ba7be51ba416e8ca012f91f2b2fc940ff734db31a615a2fcd8f8be9c8275f9b8"
    assert len(k12f["shards"]) == 48 and sum(s["nodes"] for s in k12f["shards"]) == k12f["nodes"]
    assert sum(s["done"] for s in k12f["shards"]) == k12f["unique_completed"]
    assert sum(s["residual"] for s in k12f["shards"]) == k12f["residual"]

    k12n = load("K12_nonforced/logs/k12_nonforced_certificate.json")
    assert (k12n["total_cases"], k12n["unique_completed"], k12n["residual"], k12n["nodes"]) == (348219, 256713, 91506, 57518547)
    assert k12n["found"] == k12n["leaves"] == k12n["capped"] == 0
    assert k12n["canonical_case_order_sha256"] == "7cee4eea0aa28d7d57f32c561439945833e479f478ceedfb5d139767520efabc"
    assert len(k12n["shards"]) == 32 and sum(s["nodes"] for s in k12n["shards"]) == k12n["nodes"]
    assert sum(s["done"] for s in k12n["shards"]) == k12n["unique_completed"]
    assert sum(s["residual"] for s in k12n["shards"]) == k12n["residual"]

    for name in ["k6_general_audit.json", "k7_p4ge2_audit.json", "k8_189_audit.json"]:
        p = PKG / "D8_audit/logs" / name
        assert p.is_file() and p.stat().st_size > 0, name

    print("V21_VERIFY_PASSED")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
