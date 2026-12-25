#!/usr/bin/env python3
"""Add Top-heavy beyond XII nodes to axiom-path.json under flock (idempotent)."""
import json, os, fcntl, tempfile
REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
PATH = os.path.join(REPO, "axiom-path", "axiom-path.json")

NEW = [
 dict(id="thm_tb12_q6_L42_excluded", kind="theorem", status="proved",
  name="Cell (q,|L|)=(6,42) excluded: every minimal-depth q=6 counterexample has |L|>=43",
  statement="Exact chain (m7, .ultramath/smy1s4cae/m7): 20,073,441 necessary-condition rows SHA 63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031; 339,768 keys = 329,917 coarse LP Farkas certificates + 9,851 survivors -> 178,846 LP-survivor rows SHA 07919513f300bd7efe693816f94012e7bced048a18f92067cb7abfd204b8b61c = 75,117 sharpened-window certificates + 103,729 sharp-feasible SHA 388d0db6819797185f36a7bb817214e335d327d62dec2449798830a0f90ef3f1 = 15,065 width certificates + 88,664 width-feasible search rows SHA eeff2d9e75d42ee6962fbc19b2c6f7bde4b5ffae0b4cc8ad055e9c7f2b3c7774; width-fail empty; all 420,099 exact Fraction certificates bad=0; exact complete search over 88,664 rows: 926,330,914 nodes, leaves=valid=found=0, canonical SHA 26274477a0c21541c677c8c4c322f0eb536d851ab3a685fada17d690abf2569c; independent row verifier all 20,073,441 rows bad=0; positive controls pruned/unpruned row-equal on 5,109 rows and split control 400 rows; saved verifier D6_Q6_L42_ALL_CHECKS_PASSED. Combined with accepted q=6 |L|<=41 exclusions (D2_q6_L40 / D6): every minimal-depth q=6 counterexample satisfies |L|>=43.",
  depends_on=["thm_tb9_q4_L_ge_34","thm_m6_hilbert_macaulay_lp_obstruction","lem_tb3_offset_window","lem_tb3_level_width_bound","lem_level_freezing_exact_search"], refs=[],
  lean="research/topheavy-beyond-12/recovered/q6_L42_REPORT.md"),

 dict(id="check_tb12_q6_L42_verification", kind="example", status="checked",
  name="Coordinator full saved verification of the (6,42) exclusion (m7)",
  statement="Coordinator ran bash .ultramath/smy1s4cae/m7/run_all.sh --saved-only: SOURCE_AUDIT_PASSED; verify_rows_q6 q=6 rows=20,073,441 bad=0; exact Farkas 329,917 bad=0 (109.7 s); sharp 75,117 bad=0 and width 15,065 bad=0; audit full rows=20,073,441 keys=339,768, LP partition 329,917+9,851, LP survivor rows=178,846, sharp partition 75,117+103,729, width partition 15,065+88,664, width chunks 13 ranges_ok, search part slices exact, search v7 rows=88,664 nodes=926,330,914 leaves=valid=found=0 SHA 9a3f34daf0975d3a70f2cd4250e22084caece956cc5ea42a306af9bfff85c109, canonical SHA 26274477...; SHA-256 manifest check; final line D6_Q6_L42_ALL_CHECKS_PASSED (log research/topheavy-beyond-12/recovered/m7_saved_verify.log).",
  depends_on=["thm_tb12_q6_L42_excluded"], refs=[], lean="research/topheavy-beyond-12/run_all.sh"),

 dict(id="thm_tb12_q7_q8_m39_excluded", kind="theorem", status="proved",
  name="Direct Kunz cells (q,m)=(7,39) and (8,39) completely excluded",
  statement="m2 package (.ultramath/smy1s4cae/m2): q=7,m=39: 4,361,364 rows in 9 shards, row-list SHA 86c36c9a3559ff51073dfda1dd9a2cf3e19eb49966b10ca9cb14040013ad00da, verify_rows PASS all rows, complete level-freezing search 2,123,649,935 nodes, leaves=valid=found=0, canonical log SHA 343791616a040e67f8c68ff111438a9805d18e229dae7cb05fef48a0f3987c7b; q=8,m=39: 18,686,322 rows in 38 shards, row-list SHA 7cc3ca72a8b6464fd451f7c72c304e8314acb9cf53fde09d51ccd9547c6a0f8a, verify_rows PASS all rows, complete search 6,235,129,936 nodes, zero leaves/valid/found, canonical SHA 11312ac85d5943404d3a5119a791d5505b86423fb6c69ef1adbb08d8116ca453. Re-verified exactly by research/topheavy-beyond-12/recovered/verify_recovered.py. Hence the direct Kunz box has no W<0 semigroup at m=39, q=7 or q=8.",
  depends_on=["lem_level_freezing_exact_search"], refs=[],
  lean="research/topheavy-beyond-12/recovered/verify_recovered.py"),

 dict(id="check_tb12_general_topheavy", kind="example", status="checked",
  name="General top-heavy exact audit (m4): controls, families, refutations, witnesses",
  statement="Package research/topheavy-beyond-12/D_general_topheavy passes GENERAL_TOPHEAVY_SAVED_ONLY_PASSED: 106,985 valid Kunz vectors in boxes A+B (106,978 q>=2; 50,578 top-heavy q>=4; 98 criterion-positive, all top-heavy, none (N1)); deterministic 1,200-semigroup sample (829 N1, 88 criterion-positive, 0 intersection); delta>=floor(q/2)-1 DP exact for q=4..30 with equality witnesses q=4..8; formal families S5,S6,P62 exact polynomial certificates and scalar checks t=1..40, A=4..30; P62(q,4) exhaustive non-realisability q=4,5,6 (0 realizations among 46,376 / 864,501 / 9,691,375 subsets; SHAs 827b1e9d..., 56029ec5..., 6cfff8ff...); five candidate strengthenings refuted with exact smallest box witnesses (D0>=1: m=3 k=(0,2,4); alpha_q<=alpha_1 and p_q>=1 same witness; delta>=q-3: m=3 k=(0,5,2); criterion-positive => W0<0: m=3 k=(0,5,2)). No general top-heavy exclusion is proved by this package.",
  depends_on=["thm_tb11_K8_all415_no_Wneg"], refs=[], lean="research/topheavy-beyond-12/D_general_topheavy/run_all.sh"),

 dict(id="check_tb12_K7_p4_6_25_wall", kind="example", status="checked",
  name="K=7 four near-miss signatures: p4=6..25 complete found=0; residual p4>=26",
  statement="Package research/topheavy-beyond-12/D_m6_K7_K13: K7 p4=6..25 complete, 560/560 cases, 439,353,165 nodes, leaves=found=0, all 560 PROG lines and 40 RESULT lines verified; control p4=5 reproduces accepted 28 cases/13,105,080 nodes exactly; pruning cross-check byte-identical; definition-level witness (1,26,72) m=860 rho=2 Delta=(428,438,452,456,502,503,506) p4=753 W0=-2 W=36895; no finite p4 bound proved; p4>=26 open/unbounded; exact wall not an all-p4 exclusion. Verifier verify_p4_ext.py passes.",
  depends_on=["check_tb11_K7_p4ge2_wall"], refs=[], lean="research/topheavy-beyond-12/D_m6_K7_K13/k7/scripts/verify_p4_ext.py"),

 dict(id="check_tb12_K13_walls", kind="example", status="checked",
  name="K=13 concentrated depth-4: complete stream/reduction and exact partial search walls",
  statement="Package research/topheavy-beyond-12/D_m6_K7_K13: stream SHA cdaf4684028c4ae1c323c30fda6724ebf252293d1044fd0e30fa34da74ad1171, nsol=867,105,546, signatures=14,087 (3,514 forced + 10,573 non-forced); forced 266,204 cases/3,240 sigs/6,186,562 allowed lines/max group 374; nonforced raw 966,502 -> D3gen 895,153 -> range 869,973 cases/10,353 sigs (p4 783,547/82,818/3,608), allowed reduced 58,285,883 lines (full scan optional --scan-allowed). Exact partial search walls: forced unique_completed=95,622 residual=170,582 nodes=2,606,555 leaves=found=capped=0 canonical a8441b769d5c85849d372551fd9a95b59d7f559d7c1d561bf2f1594d7be52449; nonforced unique_completed=1,882 residual=868,091 nodes=610,057 zero canonical ea6e514621e89314c75cca3718d2c2dfa77ed3892aa02c4b75ddea196a653b2f. Controls: K12 regression byte-identical (5,584 and 3,057 nodes), K13 positive witness found=290 in both modes, K13 brute m=15..22 rho<=4 zero realizations. Verifier verify_k13.py passes; walls are not exclusions.",
  depends_on=["lem_tb9_k10_nonforced_bounds"], refs=[], lean="research/topheavy-beyond-12/D_m6_K7_K13/k13_search/scripts/verify_k13.py"),

 dict(id="check_tb12_q4_L40_wall", kind="example", status="checked",
  name="q=4 |L|=40 cell: full exact reduction chain and exact partial search wall 3303/3343",
  statement="Package research/topheavy-beyond-12/D_q4_L40: 13,221,060 rows SHA af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2; 99,576 keys = 98,651 LP certs + 925 surv keys; 14,132 LP-survivor rows = 6,066 sharp certs + 8,066 feasible; 8,066 = 4,723 width certs + 3,343 width-feasible; width-fail empty; pq=0, W in [-35,-1]; repTab 36,495 entries max 315; controls 6,948+500 rows row-equal; exact search over 3,343 rows: 3,303 complete in 83/84 shards (residual 40 rows = shard 00), nodes=15,383,778,308, leaves=valid=found=0, canonical partial SHA 95e9ee10ee10455a7242f3509298ff9de0703108a35edbddc8b30f0eb5ed0435. Verifier repaired (two stale L=39 checks -> L=40; expected.json current wall) and run_all.sh --saved-only prints D8_Q4_L40_PARTIAL_WALL_VERIFIED in 25.0 s. Not an exclusion.",
  depends_on=["thm_tb11_q4_L_ge_40"], refs=[], lean="research/topheavy-beyond-12/D_q4_L40/src/verify_all.py"),

 dict(id="check_tb12_typeI_n16", kind="example", status="checked",
  name="Type-I q=4 n=16 complete exact screen and obstruction partition (82 residual rows)",
  statement="Package research/topheavy-beyond-12/D_typeI_n16: complete exact screen orig=495,300,413 rows -> 15,668 survivors (merged SHA 03b8ab758f8162fdcecb04924628f9dba32b829bfd07fffa66bff919e2a35c22; alpha2_timeouts=0); exact disjoint partition P1=4,865 + P2=10,659 + P3=62 + P4=82 = 15,668 (37,969 feasible boxes); residual 82-row file SHA 8762fda6b02fe808c487ae91209c642e4fa8e23c3eaaf5c74793aefc440cc060; smallest residual by m: p=(13,3,0), alpha=(12,4,114,615), P=2, L=162, m=748, rho=75, W(T)=17454, W0(T)=178, refined_min=-1. Positive controls: n=12 screen reproduces 18-row SHA f9e2327f...; 20,066 actual depth-4 semigroups m<=9 (5,573 basic + 498 refined) zero failures; independent Python verifier VERIFY_N16_PY PASSED (492.6 s). The 82 residual rows are not excluded; n>=17 open.",
  depends_on=["thm_tb11_q4_L_ge_40"], refs=[], lean="research/topheavy-beyond-12/D_typeI_n16/scripts/verify_n16.cpp"),

 dict(id="check_tb12_K12_nonforced_wall", kind="example", status="checked",
  name="K=12 non-forced updated exact search wall: 267,455/348,219 completed, 80,764 residual",
  statement="Package research/topheavy-beyond-12/K12_nonforced_resume: prior 256,713/348,219 wall byte-verified as prefix; new unique_completed=267,455/348,219 (+10,742), residual=80,764, nodes=58,924,788, leaves=found=capped=0, canonical case-order SHA 153a6f19e7e311779cab824387488f1af9d6f743d973e0c8051108ea9ce1a206, residual keys SHA 5a0029a38fc1b428d7b56ec7d674f40cf4814980f0e3d31c2e0f7d16f19e39ea; shards 00-02 complete, 03-31 partial; 14,791 capped keys recorded residual. Verifier passes K12_NONFORCED_RESUME_VERIFY_PASSED (SHA256SUMS manifest entry for generated __pycache__ removed 251->250). Not an exclusion.",
  depends_on=["check_tb11_K12_nonforced_wall"], refs=[], lean="research/topheavy-beyond-12/K12_nonforced_resume/scripts/verify_k12_nonforced.py"),

 dict(id="check_tb12_recovered_walls", kind="example", status="checked",
  name="Recovered m1/m2/m3/m8/m10 exact walls and m2 complete q7/q8 exclusions",
  statement="Recovered packages under .ultramath/smy1s4cae re-verified by research/topheavy-beyond-12/recovered/verify_recovered.py (exact int/SHA-256, no floating point). m2: q7,m39 complete 4,361,364 rows 9 shards nodes 2,123,649,935 found=0 log SHA 34379161...; q8,m39 complete 18,686,322 rows 38 shards nodes 6,235,129,936 found=0 SHA 11312ac8...; q9,m39 partial prefix 68/155 shards, 34,000,000 rows, nodes 4,191,919,112, residual 43,300,080, canonical 5b8af2a0..., extra shard 69 500,000 rows/62,714,495 nodes. m1 (7,43): 14,104,928 rows SHA 586f4dd0..., verify_rows PASS, rep bound PASS, wall 109/283 shards, 5,469,000 rows, residual 8,635,928, nodes 7,641,181,126, state_rows_sha256 448368aa..., completed_shards_log_sha256 38211368..., saved control output logs absent. m3 (5,39): 17,931,541 rows SHA 7734698c..., 209,522 keys=205,271+4,251, 71,262 rows, sharp 23,238+48,024, width 8,812+39,212; search 629/26,372 chunks, 13,469 rows, nodes 6,505,200,560, residual 25,743, canonical 214b2db5... . m10 (10,38): 194,586,675 rows SHA 7fe73ed5..., 390 shards verify_rows PASS, search 223/390 shards, 111,500,000 rows, nodes 11,448,121,728, residual 83,086,675, canonical d8e34413..., manifest ea041b33..., rows prefix 63630023.... m8 K12 forced: 106,675/116,858 completed, residual 10,183, nodes 75,898,331, canonical 8f200f77..., verify_k12_forced.py passes. All are exact walls unless stated complete.",
  depends_on=["thm_tb12_q7_q8_m39_excluded","check_tb11_K12_forced_wall"], refs=[], lean="research/topheavy-beyond-12/recovered/verify_recovered.py"),

 dict(id="check_tb12_integration", kind="example", status="checked",
  name="Beyond-XII integration: five in-package verifiers plus recovered compact verifier",
  statement="research/topheavy-beyond-12/run_all.sh --saved-only runs: D_general_topheavy saved-only (GENERAL_TOPHEAVY_SAVED_ONLY_PASSED), D_m6_K7_K13 run_all.sh (M6_D9_RUN_ALL_PASSED: K7_P4_EXT_VERIFY_PASSED + K13_SEARCH_VERIFY_PASSED), D_q4_L40 saved-only (D8_Q4_L40_PARTIAL_WALL_VERIFIED 25.0 s), D_typeI_n16 run_all.sh (ALL N16 TYPE-I CHECKS PASSED), K12_nonforced_resume saved-only (K12_NONFORCED_RESUME_VERIFY_PASSED), recovered/verify_recovered.py (VERIFY_RECOVERED_PASSED; m2 q7/q8 complete exclusions and m1/m3/m8/m10 exact walls), and m7 run_all.sh --saved-only (D6_Q6_L42_ALL_CHECKS_PASSED; log recovered/m7_saved_verify.log); final line BEYOND12_RUN_ALL_PASSED. Repairs: D_q4_L40 verify_all.py stale L=39 checks fixed to 40 and expected.json updated to 3,303/3,343 wall; K12_nonforced_resume generated __pycache__ entry removed from SHA256SUMS.",
  depends_on=["thm_tb12_q6_L42_excluded","thm_tb12_q7_q8_m39_excluded","check_tb12_general_topheavy","check_tb12_K7_p4_6_25_wall","check_tb12_K13_walls","check_tb12_q4_L40_wall","check_tb12_typeI_n16","check_tb12_K12_nonforced_wall","check_tb12_recovered_walls"], refs=[],
  lean="research/topheavy-beyond-12/run_all.sh"),
]

def main():
    lkpath = PATH + ".lock"
    with open(lkpath, "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        with open(PATH) as f: data = json.load(f)
        nodes = data["nodes"]
        idx = {n["id"]: i for i, n in enumerate(nodes)}
        added = updated = 0
        for nd in NEW:
            if nd["id"] in idx:
                nodes[idx[nd["id"]]] = nd; updated += 1
            else:
                nodes.append(nd); idx[nd["id"]] = len(nodes) - 1; added += 1
        fd, tmp = tempfile.mkstemp(dir=os.path.dirname(PATH), prefix=".axpath-", suffix=".tmp")
        with os.fdopen(fd, "w") as f:
            json.dump(data, f, indent=1, ensure_ascii=False); f.write("\n")
        os.replace(tmp, PATH)
        print("add_axiom_nodes_tb12: added=%d updated=%d total=%d" % (added, updated, len(nodes)))

if __name__ == "__main__":
    main()
