#!/usr/bin/env python3
"""Add Top-heavy beyond XIII nodes to axiom-path.json under flock (idempotent)."""
import json, os, fcntl, tempfile
REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
PATH = os.path.join(REPO, "axiom-path", "axiom-path.json")

NEW = [
 dict(id="thm_tb13_q5_L39_excluded", kind="theorem", status="proved",
  name="Cell (q,|L|)=(5,39) excluded: every minimal-depth q=5 counterexample has |L|>=40",
  statement="Exact chain (m3, research/topheavy-beyond-13/m3_q5_L39): 17,931,541 necessary-condition rows SHA 7734698c0db893452f20e4cffe2eb43e98af8c3be47f1fcb8931412c818bee75; 209,522 keys = 205,271 exact Fraction LP Farkas certificates (bad=0) + 4,251 survivor keys; 71,262 LP-survivor rows; sharp partition 23,238 certificates + 48,024 feasible; width partition 8,812 certificates + 39,212 width-feasible search rows, width-fail empty; W in [-56,-1], p_q in {0:38310,1:902}. Complete exact search over 26,372 chunks / 39,212 rows in 26,372/26,372 chunks: 9,381,021,753 nodes, leaves=valid=found=0, canonical complete SHA 91dc52ea13630ceabc37ab6706553c75bcbbfa6c69cf2bb2c6b3ae1a7074f781. Baseline prior wall 629 chunks/13,469 rows/6,505,200,560 nodes SHA 214b2db5...; extension 25,743 chunks/rows/2,875,821,193 nodes. Independent combined check Q5_L39_COMPLETE_SEARCH_INDEPENDENT_CHECK_PASSED; copied verifier D3_Q5_L39_VERIFY_PASSED. Combined with accepted q=5 |L|<=38 exclusions, every minimal-depth q=5 counterexample has |L|>=40; q=5 |L|>=40 open.",
  depends_on=["check_tb12_recovered_walls","lem_level_freezing_exact_search"], refs=[],
  lean="research/topheavy-beyond-13/m3_q5_L39/scripts/verify_d3.py"),

 dict(id="check_tb13_q5_L39_verification", kind="example", status="checked",
  name="Coordinator verification of the complete (5,39) exclusion (m3 copy + independent check)",
  statement="Coordinator copied .ultramath/smy29yzus/m3 to research/topheavy-beyond-13/m3_q5_L39 (verify_sharp.py input root redirected to read-only prior package and LOCAL_PINS verify_sharp.py hash updated to 59012501...; source pin e6b23507... retained). Run: bash run_all.sh --saved-only -> D3_Q5_L39_VERIFY_PASSED, D3_RUN_ALL_PASSED (log results/verification/topheavy-beyond-13-m3-saved-only.out). Independent combined-chunk check over all 26,372 inputs and outputs: combined 26,372 chunks / 39,212 rows / 9,381,021,753 nodes / canonical 91dc52ea... -> Q5_L39_COMPLETE_SEARCH_INDEPENDENT_CHECK_PASSED (research/topheavy-beyond-13/q5_L39_combined_check.log).",
  depends_on=["thm_tb13_q5_L39_excluded"], refs=[], lean="research/topheavy-beyond-13/run_all.sh"),

 dict(id="thm_tb12_q6_L42_excluded_audited", kind="theorem", status="proved",
  name="Cell (q,|L|)=(6,42) excluded, independently audited: every minimal-depth q=6 counterexample has |L|>=43",
  statement="Accepted beyond-XII theorem thm_tb12_q6_L42_excluded independently re-audited by m6/a4 (research/topheavy-beyond-13/m6_q6_L42_audit): all 20,073,441 necessary-condition rows independently re-derived bad=0 (SHA 63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031); all 329,917 LP + 75,117 sharp + 15,065 width exact Fraction certificates re-verified bad=0 by both saved and independent verifiers; exact key/row/chunk partitions and hashes audited; complete search 88,664 rows / 926,330,914 nodes / leaves=valid=found=0 / canonical 26274477a0c21541c677c8c4c322f0eb536d851ab3a685fada17d690abf2569c; enumerator/pruned-unpruned/split/sample/1,009-row/negative controls pass; package SHA256SUMS 18 entries OK; logs AUDIT_INDEP_PASSED (132.3 s) and D4_Q6_L42_INDEP_ALL_CHECKS_PASSED. Combined with accepted q=6 |L|<=41 exclusions, every minimal-depth q=6 counterexample has |L|>=43.",
  depends_on=["thm_tb12_q6_L42_excluded"], refs=[], lean="research/topheavy-beyond-13/m6_q6_L42_audit/run_all.sh"),

 dict(id="thm_tb13_typeI_q4_n16_excluded", kind="proved_placeholder_removed", status="proved",
  name="Type-I q=4, n=16 excluded: all 82 residual rows obstructed; type-I q=4 excluded for n<=16",
  statement="Package research/topheavy-beyond-13/m4_typeI_K7 (m4/d6, accepted after repair). Input 82 residual screen rows SHA 8762fda6b02fe808c487ae91209c642e4fa8e23c3eaaf5c74793aefc440cc060. Exact obstruction proves 172 non-positive configurations: 156 single_shave, 11 structural_r1r2, 3 m0zero_p4_collision, 1 m0zero_p3_saturation, 1 m0zero_p1_saturation (row 10112; m0=0 classification in REPORT.md: r=#{u in Delta:2u<tau}, p>0 gives C(r+1,2)<=p, m0=0 forces pair sums into D2 with |D2|=a<=3, r=1 => p<=a, r=2 => a=3 D2={2a,a+b,2b} unique extra a,2b-a so p in {3,4}; row 10112 p=a=1 has |A21|>=181>180 forcing a v with all 91 pair sums in window, M<=386, diameter<=109, |A3|>=453>328 triple-sum integers). VERIFY_SHAVE82 PASSED, VERIFY_N16 PASSED, POSCONTROL_SHAVE total_semigroups=20066 checked_q4_m_gt_3rho=11712 failures=0, STAGE1_TYPEI_PASSED, M4_ALL_CHECKS_PASSED. So type-I q=4 is excluded for n<=16; n>=17 open.",
  depends_on=["check_tb12_typeI_n16","thm_tb11_q4_L_ge_40"], refs=[],
  lean="research/topheavy-beyond-13/m4_typeI_K7/scripts/verify_shave82.py"),

 dict(id="check_tb13_K7_p4_36_wall", kind="example", status="checked",
  name="K=7 four near-miss signatures: p4=6..36 complete found=0; residual p4>=37 open",
  statement="Package research/topheavy-beyond-13/m4_typeI_K7/k7_ext: accepted p4=6..25 regression verifier reproduces 560 cases / 439,353,165 nodes leaves=found=0 (p4=5 28-case control 13,105,080 nodes; pruning log byte-identical control). Extended exact search p4=26..36 with same engine SHA 60496f7e... and records SHA 9546ee5c...: cases 224, nodes 473,502,451, per-p4 nodes 26:34,176,613 27:35,727,303 28:37,366,593 29:39,053,918 30:40,819,670 31:42,665,000 32:44,586,028 33:46,566,482 34:48,662,534 35:50,818,981 36:53,059,329. Total p4=6..36 complete 868 cases, 912,855,616 nodes, leaves=found=0; K7_P4_EXT_6_36_VERIFY_PASSED; K7_EXT_ALL_CHECKS_PASSED. Residual p4>=37 open/unbounded; not an all-p4 exclusion.",
  depends_on=["check_tb12_K7_p4_6_25_wall"], refs=[],
  lean="research/topheavy-beyond-13/m4_typeI_K7/k7_ext/scripts/verify_p4_ext_6_36.py"),

 dict(id="check_tb13_uniform_macaulay_inequalities", kind="example", status="checked",
  name="Uniform closed-form Macaulay inequalities I3/I4/I5 with exact symbolic duals (m1, coordinator-verified)",
  statement="Package research/topheavy-beyond-13/m1_uniform_inequalities (member m1 ended without Ultramath submission; coordinator ran src/verify_all.py -> M1_UNIFORM_INEQUALITIES_PASSED). Exact symbolic Farkas duals from accepted coarse Hilbert-Macaulay LP prove: I3 for all q>=4: 3(alpha3-p3) <= (A-1)alpha2 + (2A+1)p2 + 3 C(A+1,2) + 3 C(p2+1,2); I4 for q>=5 interior and q=4 top-level: 4(alpha4-p4) <= (A-1)(alpha3-p3)+4 M4 (4 alpha_q for q=4); I5 for q>=6 interior and q=5 top-level: 5(alpha5-p5) <= (A-1)(alpha4-p4)+5 M5 (5 alpha_q for q=5), with exact integer capacity sums M4 (8 types) and M5 (18 types) defined in REPORT.md and src/inequalities.py/lp_dual.py. Controls: box 106,985 valid Kunz vectors (106,978 q>=2, 50,578 top-heavy q>=4), box SHA c7fefe2663b20cd48a96533373f5a3281ff751cbd7a398530c3fc37de7f7fc00; 190,068 exact dual checks dual_bad=0; random seed 20261225 6,000 trials / 5,679 semigroups / 4,448 q>=4 zero violations; zero violations on all nine LP-survivor/sharp-feasible/width-feasible subset files; boundary/tamper controls exact. Exact early pruning on full row lists: q4 L40 rows 13,221,060, union violations 4,902,726 (I3 459,352, I4 4,898,638), survive 8,318,334, viol SHA c390770cabae9de72cc8630633473daf7cc6c8b906911ab020b8fa9381e94836; q5 L39 rows 17,931,541, union 6,429,404 (I3 1,330,222, I4 701,839, I5 6,403,027), survive 11,502,137, viol SHA e871786decc41c14e4c7fc82accc9c0b0b83b263e0300c403566556d00654337; q6 L42 rows 20,073,441, union 2,180,887 (I3 1,343,709, I4 983,024, I5 686,194), survive 17,892,554, viol SHA 00e1420ab83decaa15605cb50c137d08341e251faf7763b7f9b822d928c77f06. Early filters only, not cell exclusions; no Lean formalisation.",
  depends_on=["thm_m6_hilbert_macaulay_lp_obstruction"], refs=[],
  lean="research/topheavy-beyond-13/m1_uniform_inequalities/src/verify_all.py"),

 dict(id="check_tb13_K12_nonforced_wall", kind="example", status="checked",
  name="K=12 non-forced updated exact wall: 279,078/348,219 completed, 69,141 residual",
  statement="Package research/topheavy-beyond-13/m7_K12_nonforced (m7/d5 stopped active). Baseline accepted wall 267,455/348,219, residual 80,764, nodes 58,924,788, canonical 153a6f19..., residual keys 5a0029a3..., capped recorded 14,791. Six exact runs added 11,623 keys (run01 cap1000 +871; run02 cap150 +2,286; run03 +1,708; run04 +2,158; run05 +2,669; run06 +1,931). Current verified wall via myaudit/verify_k12n_wall.py --mode updated --pins myaudit/pins_updated.json: completed=279,078 residual=69,141 nodes=60,394,208 leaves=0 found=0 capped_in_outputs=0, canonical case-order SHA 699631c4576a65a3997e01a8a2e0c38fe42e0dd133f95abe81ccaaddb18868b0, residual keys SHA f651c96ddfd06b04922ce48f8ee5a25f9ef95e0e8964099d3d65899b02a83ff1, capped_recorded=47,123 cap_hist {150:31601,200:11931,300:2860,1000:731}, baseline byte prefix all 32 shards True. Not an exclusion.",
  depends_on=["check_tb12_K12_nonforced_wall"], refs=[],
  lean="research/topheavy-beyond-13/m7_K12_nonforced/K12_nonforced_resume/myaudit/verify_k12n_wall.py"),

 dict(id="check_tb13_K12_forced_wall", kind="example", status="checked",
  name="K=12 forced-both updated exact wall: 106,675/116,858 completed, 10,183 residual",
  statement="research/topheavy-beyond-13/K12_forced_update/verify_k12_forced_update.py pins engine/data/cases hashes and validates every CASE12 line of .ultramath/smy1s4cae/m8/K12_forced outputs: unique_completed=106,675/116,858, residual=10,183, nodes=75,898,331, leaves=found=capped=duplicates=foreign=0, 0/48 complete shards (48 partial), canonical case-order SHA 8f200f7717421ec27ba9b278958d61b299e1c5b40464b0ddb36c7054a3b6471a. Prior stored m8 report is an old beyond-XI snapshot; current outputs verified. Not an exclusion.",
  depends_on=["check_tb12_recovered_walls"], refs=[],
  lean="research/topheavy-beyond-13/K12_forced_update/verify_k12_forced_update.py"),

 dict(id="check_tb13_q10_m38_wall", kind="example", status="checked",
  name="Direct Kunz (q,m)=(10,38) updated exact wall: 307 shards completed, prefix 305/390",
  statement="Package research/topheavy-beyond-13/m5_q10_m38 (m5/d1 stopped active). Row list 194,586,675 rows in 390 shards SHA 7fe73ed5...; verify_rows PASS all 390. Baseline beyond-XII wall prefix 223/390, 111,500,000 rows, 11,448,121,728 nodes, canonical d8e34413..., manifest ea041b33..., residual 167 shards/83,086,675 rows. Extension ext_logs has 84 new valid DONE logs (shards 223..304,306,308; 42,000,000 rows, 8,446,801,784 nodes, zero leaves/valid/found). Combined wall via verify_d1.py --fast --write-cert (cert_final_wall.json, VERIFY_D1_SAVED_AUDIT_PASS_PARTIAL_WALL): completed shards 307/390, rows 153,500,000, nodes 19,894,923,512, canonical completed-log SHA 747d01fe..., manifest 57a20918...; contiguous prefix 305/390, rows 152,500,000, nodes 19,650,015,197, canonical 60383401..., manifest 5a3fd457...; extras [306,308]; residual after prefix 85 shards/42,086,675 rows. Stored resume_last_summary.txt is stale at 297 shards. Not an exclusion.",
  depends_on=["check_tb12_recovered_walls"], refs=[],
  lean="research/topheavy-beyond-13/m5_q10_m38/verify_d1.py"),

 dict(id="thm_tb13_q4_L40_excluded", kind="theorem", status="proved",
  name="Cell (q,|L|)=(4,40) excluded: every minimal-depth q=4 counterexample has |L|>=41",
  statement="Complete exact search over all 3,343 width-feasible rows (reduction chain research/topheavy-beyond-12/D_q4_L40 re-audited by m8: 13,221,060 rows SHA af914bddbb51a99c2c60022a96bc0593ad731000d9c3c9d1d9478e913f3785a2; 98,651 LP + 6,066 sharp + 4,723 width exact Fraction certificates bad=0; 3,343 width-feasible rows SHA db08f59d061acdc242390f70e2aa5ccd40e53ebc2d571ab58a20c6e2fc9685bb; width-fail empty; pq=0 W in [-35,-1]; controls 6,948+500 row-equal). Residual rows 0..39: all completed; row 23 nodes 272,886,119; row 28 (m=117,rho=67,alpha=(1,8,17),p=(8,0),rstar=49) completed by exact 49-branch decomposition: branches 1..24 nodes=1; branches 25..49 nodes sum 3,216,434,425, leaves=valid=found=0; decomposition exactness validated against full row logs on rows 5,12,22 (7,321,196 / 13,963,858 / 22,899,078 nodes). Final complete state: 3,343/3,343 rows, 84/84 shards, total nodes 20,729,644,137 (shard 00 stitched 5,345,865,829 + shards 01..83 15,383,778,308), leaves=valid=found=0, canonical row SHA 32a22f1ad773bad936097fac21fa8d76670954afb3227d55d49db1432ee32482, canonical full-log SHA 8dfd442dd65c2de42c52fab286570ee31f476e0fe08176c41cfc5581939a3676. Verified by Q4_L40_COMPLETE_SEARCH (q4_L40_complete/verify_q4_l40.py) and D8_Q4_L40_VERIFY_PASSED COMPLETE_EXCLUSION (m8 verify_d8.py --skip-slow). Combined with accepted q=4 |L|<=39 exclusions, every minimal-depth q=4 counterexample has |L|>=41; q=4 |L|>=41 open.",
  depends_on=["check_tb12_q4_L40_wall","lem_level_freezing_exact_search"], refs=[],
  lean="research/topheavy-beyond-13/q4_L40_complete/verify_q4_l40.py"),

 dict(id="check_tb13_q4_L40_complete_search", kind="example", status="checked",
  name="Coordinator verification of the complete (4,40) search (row 28 branch decomposition + two verifiers)",
  statement="Row 28 branches 1..49 complete via research/topheavy-beyond-13/m8_q4_L40_K12/run_row28_branches.py (build/search_q4_branch); each branch JSON row=28 r=rstar=49, zero leaves/valid/found; nodes sum 3,216,434,425 equals assembled row_028.log nodes=3216434425. verify_q4_l40.py pins input/binary/source SHA (db08f59d..., 70b2f5a4..., 105dba48...), parses all 83 shard logs plus all 40 residual row logs, verifies 3,343-row coverage, zero leaves/valid/found, every 49-branch record and node sum, emits Q4_L40_COMPLETE_SEARCH rows=3343 nodes=20729644137 canonical_row_sha256=32a22f1a... canonical_full_log_sha256=8dfd442d... (results/search_certificate_complete.json). Copied m8 verify_d8.py (saved-shard loop patched to skip stitched shard_00_0_40.log; validated in complete step) --skip-slow emits D8_Q4_L40_VERIFY_PASSED COMPLETE_EXCLUSION canonical_sha256=8dfd442d....",
  depends_on=["thm_tb13_q4_L40_excluded"], refs=[],
  lean="research/topheavy-beyond-13/q4_L40_complete/verify_q4_l40.py"),

 dict(id="check_tb13_integration", kind="example", status="checked",
  name="Beyond-XIII integration: top-level run_all.sh passes all saved exact verifiers",
  statement="research/topheavy-beyond-13/run_all.sh --saved-only runs: component manifests m1(14 entries, regenerated after stale upstream manifest)/m2/m4/m6 and pinned m6 saved logs; K12 forced verifier (106,675/116,858, canonical 8f200f77...); m1 verify_all.py (M1_UNIFORM_INEQUALITIES_PASSED); m2 verify_all.py (D2_M39_Q789_VERIFY_ALL_PASS); m3 run_all.sh --saved-only (D3_Q5_L39_VERIFY_PASSED, D3_RUN_ALL_PASSED); m4 run_all.sh (M4_ALL_CHECKS_PASSED); m6 saved audit checks (manifest, AUDIT_INDEP_PASSED, D4_Q6_L42_INDEP_ALL_CHECKS_PASSED; --full reruns full m6 audit); m5 verify_d1.py --fast (VERIFY_D1_SAVED_AUDIT_PASS_PARTIAL_WALL, completed_shards=307); m7 verify_k12n_wall.py updated pins (completed=279,078, canonical 699631c4...); q4 verify_q4_l40.py (Q4_L40_COMPLETE_SEARCH, 20,729,644,137 nodes, canonical row 32a22f1a..., full log 8dfd442d...); m8 verify_d8.py --skip-slow (D8_Q4_L40_VERIFY_PASSED COMPLETE_EXCLUSION). Final line BEYOND13_RUN_ALL_PASSED (saved-only). Log saved under results/verification/topheavy-beyond-13-run_all_saved_only.out.",
  depends_on=["thm_tb13_q5_L39_excluded","check_tb13_q5_L39_verification","thm_tb12_q6_L42_excluded_audited","thm_tb13_typeI_q4_n16_excluded","check_tb13_K7_p4_36_wall","check_tb13_uniform_macaulay_inequalities","check_tb13_K12_nonforced_wall","check_tb13_K12_forced_wall","check_tb13_q10_m38_wall","thm_tb13_q4_L40_excluded","check_tb13_q4_L40_complete_search","check_tb12_integration"], refs=[],
  lean="research/topheavy-beyond-13/run_all.sh"),
]
# fix accidental placeholder kind on the type-I node
for nd in NEW:
    if nd["id"] == "thm_tb13_typeI_q4_n16_excluded":
        nd["kind"] = "theorem"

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
        print("add_axiom_nodes_tb13: added=%d updated=%d total=%d" % (added, updated, len(nodes)))

if __name__ == "__main__":
    main()
