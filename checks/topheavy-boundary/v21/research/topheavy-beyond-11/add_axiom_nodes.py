#!/usr/bin/env python3
"""Add Top-heavy beyond XI (swarm smy1670gf) nodes to axiom-path.json under flock.

Idempotent by node id: existing ids are replaced with the current definitions.
Re-reads axiom-path/axiom-path.json inside the exclusive lock and writes it
atomically (temp file + os.replace). Exact string data only.
Usage: python3 research/topheavy-beyond-11/add_axiom_nodes.py
"""
import json
import os
import fcntl
import tempfile

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
PATH = os.path.join(REPO, "axiom-path", "axiom-path.json")

NEW = [
 dict(id="thm_tb11_q4_L35_39_excluded", kind="theorem", status="proved",
  name="Cells (q,|L|)=(4,35),(4,36),(4,37),(4,38),(4,39) excluded (m5/d8)",
  statement="Exact exclusion of the five q=4 frontier cells L=35..39 using the accepted (4,33) pipeline (17 inherited sources byte-identical to D4_q4_L33/src, only verify_all.py constants/paths plus added gzip/width-fail/repTab/shard checks). Per cell: L=35 rows=3,412,333 SHA e436e77f... gzip 4a6a8b3d..., keys 40,421 = 39,948 LP certs + 473 survivors -> 5,466 rows = 2,537 sharp + 2,929 feasible = 1,791 width certs + 1,138 width-feasible, search 1,138 rows / 29 shards / 429,467,206 nodes / leaves=valid=found=0 / canonical SHA 3df25244..., repTab 11,519 max 217, W in [-27,-1]; L=36 rows=4,537,987 SHA ff754a1c... gzip de8ed906..., keys 48,541 = 48,014 LP + 527 survivors -> 6,754 = 2,918 sharp + 3,836 feasible = 2,355 width + 1,481 feasible, 1,481 rows / 38 shards / 1,092,130,704 nodes / SHA 9cfaa79b..., repTab 15,173 max 220; L=37 rows=5,984,344 SHA 2609bb5c... gzip 767ec2c6..., keys 58,754 = 58,104 LP + 650 survivors -> 8,304 = 3,541 sharp + 4,763 feasible = 2,910 width + 1,853 feasible, 1,853 rows / 47 shards / 1,974,246,978 nodes / SHA 7c5cb184..., repTab 19,256 max 220; L=38 rows=7,841,174 SHA 2b1bd596... gzip c8679231..., keys 70,341 = 69,611 LP + 730 survivors -> 9,900 = 4,332 sharp + 5,568 feasible = 3,361 width + 2,207 feasible, 2,207 rows / 56 shards / 3,537,726,511 nodes / SHA 70c9d703..., repTab 23,397 max 265; L=39 rows=10,209,541 SHA 9e0f8be5... gzip 4d6e000b..., keys 83,931 = 83,093 LP + 838 survivors -> 11,881 = 5,179 sharp + 6,702 feasible = 3,969 width + 2,733 feasible, 2,733 rows / 69 shards / 8,049,151,322 nodes / SHA eaea79d9..., repTab 29,396 max 265. Totals 36,985,379 rows; 331,663 exact Fraction certificates (298,770 LP + 18,507 sharp + 14,386 width) all bad=0; width-fail empty; 9,412 searched rows / 239 shards / 15,082,722,721 nodes / leaves=valid=found=0; controls 6,948+500 rows pruned/unpruned row-equal valid 69,649/7,981 found=0. Coordinator re-ran --saved-only on all five packages (90.6/66.1/82.5/121.2/189.0 s; MANIFEST_OK 85/89/98/107/124; D8_Q4_L*_VERIFY_PASSED); member ran full byte-identical rerun for L=35 (577 s), full reruns L=36..39 not run (artifacts saved-only exact-verified).",
  depends_on=["thm_tb9_q4_L_ge_34","thm_m6_hilbert_macaulay_lp_obstruction","lem_tb3_offset_window","lem_tb3_level_width_bound","lem_level_freezing_exact_search"], refs=[],
  lean="research/topheavy-beyond-11/D8_q4_L39/src/verify_all.py"),

 dict(id="thm_tb11_q4_L_ge_40", kind="theorem", status="proved",
  name="Every minimal-depth counterexample at depth q=4 satisfies |L|>=40 (D1/m1 + m5/d8)",
  statement="Cell (q,|L|)=(4,34) excluded (D1_q4_L34: 2,539,913 rows SHA 497975ac5820539c8830040ff43ccba20a90753001c3be5f8e74980f7a047702; 33,200 keys = 32,796 exact Fraction LP Farkas certificates + 404 survivor keys -> 4,507 LP-survivor rows = 2,242 sharp certificates + 2,265 sharp-feasible = 1,395 width certificates + 870 width-feasible, width-fail empty, W in [-22,-1], pq=0; exact search over all 870 rows in 22 shards: 245,132,488 nodes leaves=valid=found=0 canonical SHA d6481dbef1ec4fdfcb67f2b8cd51e180aaa616fae7d4196b7023395407234442; repTab 8,623 entries max 180; controls 6,948+500 rows row-equal; 17 inherited sources byte-identical; coordinator full rerun 394.4 s and D8 independent audit D1_Q4_L34_AUDIT_PASSED). Combined with cells L=35..39 excluded (thm_tb11_q4_L35_39_excluded) and accepted L<=33 exclusion (thm_tb9_q4_L_ge_34): every minimal-depth counterexample at depth q=4 satisfies |L|>=40. Cells |L|>=40 remain open.",
  depends_on=["thm_tb9_q4_L_ge_34","thm_tb11_q4_L35_39_excluded","thm_m6_hilbert_macaulay_lp_obstruction","lem_tb3_offset_window","lem_tb3_level_width_bound","lem_level_freezing_exact_search"], refs=[],
  lean="research/topheavy-beyond-11/D1_q4_L34/src/verify_all.py"),

 dict(id="check_tb11_d1_q4_L34", kind="example", status="checked",
  name="Coordinator full verification of D1 (4,34) and D8 independent audit",
  statement="Coordinator ran bash research/topheavy-beyond-11/D1_q4_L34/run_all.sh --saved-only (exit 0, 23.8 s, D4_Q4_L34_VERIFY_PASSED, SHA256SUMS 76 files OK) and full run_all.sh (394.4 s, exit 0, log logs/coord_full.out): canonical enumeration 2,539,913 rows SHA 497975ac... byte-identical, independent enumeration byte-identical, LP/sharp/width partitions exact and certificates bad=0, search over 870 rows in 22 shards nodes=245,132,488 leaves=valid=found=0 canonical SHA d6481dbe..., repTab 8,623 max 180, controls 6,948+500 row-equal. D8 independent audit (research/topheavy-beyond-11/D8_audit/scripts/audit_d1_q4_L34.py, log d1_q4_L34_audit.log) passes D1_Q4_L34_AUDIT_PASSED. Only verify_all.py adapted from D4_q4_L33 (documented constants/paths diff); 17 other sources byte-identical. Hence cell (4,34) excluded and every minimal-depth q=4 counterexample has |L|>=35 (then |L|>=40 with L=35..39).",
  depends_on=["thm_tb11_q4_L_ge_40"], refs=[],
  lean="research/topheavy-beyond-11/D1_q4_L34/run_all.sh"),

 dict(id="thm_tb11_K6_general", kind="theorem", status="proved",
  name="Concentrated depth-4 K=6 completed via general-K stream and Lemmas 1-3: all 61 signatures admit no W<0 realization",
  statement="Fresh general-K enum_abstract_stream 6 1 gives 12,510 SOL / 61 signatures (stream SHA b7bca1c4b429b0f4b1d909f740ed8a8d748d31f7d23f908aaf22d57c3874cb8d; independent Python re-enumeration identical); 27 forced-both + 34 nonforced; 237 distinct tuples. Forced Lemmas 1-2: bound A kills 26, exact sharp D3 kills boundary (3,19,56) (max bound 53 < minW 55; refined bound <=54<55; correction of a prior equality sub-argument: tau=75 gives b0=51, 3b0=153, T-3b0=7, not delta0=2/T-3b0=9; conclusion unchanged). Nonforced Lemmas 1-3: raw 433 p4=0 cases -> D3gen 433 -> range 272 cases / 28 signatures (161 cases / 6 signatures eliminated); cases SHA e0560fd49830e0ce667659a69902308fe5562704af25a6bb48ea46e07bc4ab49, allowed SHA 665fbb4b8512430b33585600b6968330c47da01f8a67232a5dcf48afe3a8cade. Exact search search_k6_gen (5-line diff from accepted search_k11_gen) 8/8 shards 272/272 unique keys nodes=621 leaves=found=capped=0 canonical output SHA 951b473363556261caaf65d5224abc3a1410e1123b3aa321ab281090d4ac4429. 34 witnesses verified from definitions (witness SHA 04d27a6ebdb7669a513655ae1b48b38f7a7e55794eff3a037183ed03358109c0, signature SHA efbde19b...); 27 structural exclusions re-derived; controls brute 82 realizations/20 groups recovered exactly in both modes, 272-case NONE control nodes 9120 found=0, inherited p4zero_all rerun 433 cases nodes=148,742,945 leaves=73,233,153 found=0 byte-identical. Coordinator ran --saved-only (1.5 s) and --full (18.7 s) both exit 0; D8 independent audit K6_GENERAL_D8_AUDIT_PASSED. Hence every concentrated depth-4 K=6 numerical semigroup satisfies W>=0 for all m.",
  depends_on=["lem_tb9_k10_nonforced_bounds"], refs=[],
  lean="research/topheavy-beyond-11/K6_general/scripts/verify_k6_general.py"),

 dict(id="check_tb11_d2_K6_general", kind="example", status="checked",
  name="Coordinator and D8 verification of K=6 general-K package",
  statement="Coordinator ran bash research/topheavy-beyond-11/K6_general/run_all.sh --saved-only (exit 0 ~1.5 s, K6_GENERAL_VERIFY_PASSED, SHA256SUMS 93 files OK) and --full (18.7 s, exit 0): fresh enum_abstract_stream 6 1 / analyze_k 6 / Lemma 1-3 reduction / 8 search shards / controls reproduced byte-identically. D8 independent audit (research/topheavy-beyond-11/D8_audit/scripts/audit_k6_general.py, log k6_general_audit.log) passes K6_GENERAL_D8_AUDIT_PASSED: fresh -O2 rebuilds byte-identical, 12,510 SOL / 61 SIG, 27 forced (0 cases) + 34 nonforced (433 raw -> 272 reduced), fresh engine reruns 8/8 shards byte-identically nodes=621 leaves=found=0 canonical SHA 951b4733..., 34/34 witnesses verified from definitions, brute 82-realization controls exact.",
  depends_on=["thm_tb11_K6_general"], refs=[],
  lean="research/topheavy-beyond-11/K6_general/run_all.sh"),

 dict(id="thm_tb11_K8_189_no_Wneg", kind="theorem", status="proved",
  name="All 189 non-forced K=8 near-miss signatures admit no W<0 realization (D3/m3)",
  statement="Fresh audit of sols_k8.txt (505,407 SOL / 415 signatures = 191 forced-both + 224 nonforced; 189 = nonforced minus 35 = 189 verified translation witness signatures). Correction to brief: 11 of the 189 signatures have p_max=1 (all 120 raw p4=1 cases included; 36 survive range in 5 signatures); no p4=0 assumption is used. D10 reduce_nonforced.py 8 exact: raw 4,963 (p4 {0:4843,1:120}) -> D3gen 4,963 -> range 3,968 cases / 171 signatures (p4 {0:3932,1:36}; 995 cases / 18 sigs eliminated); cases SHA d844705f2f684ed16d2bf83dc7fe2f0879a3dda6b62096b8f04181c0acf2f6f5, allowed SHA 7e8d31ee6fd5db91411b7ec46bb3236bdf19ac8f648e529cd921da0e475ed34f. Exact search search_k8_gen (audited D10 search_k10_gen with only K=8 run_case/CASE8/D-length changes; pruning unchanged) over all 3,968 cases in 32 deterministic shards (idx%32): 3,968/3,968 unique keys, nodes=33,195, leaves=found=capped=0, canonical case-order SHA b266af75d4c84aba3f867cebc1e6eac8c20cd3e9be0f09aa696004a65cef095c; NONE-allowed-mode cross-check nodes=4,311,436 found=0 canonical SHA 3e6710fac86d002a4dfc1c30d494b7cebf95206c8bfb9e0e32014f9795c96cde; legacy inherited-engine 208-case partial cross-check 55,055,568 nodes found=0; controls A-E (m5 11-case node-exact; K=3,4 brute 84; K=8 brute 123,123 sets, 8 positive groups incl p4=9,10; m5 648 found=0; two dmax=0 positives found 14 and 4). Coordinator saved-only verifier pass + independent shard parser confirms all 3,968 lines/nodes/canonical SHA; D8 independent audit updated to final grammar reports COMPLETE 3968/3968 nodes=33195 canonical b266af75....",
  depends_on=["lem_tb9_k10_nonforced_bounds"], refs=[],
  lean="research/topheavy-beyond-11/K8_189/src/verify_k8_189.py"),

 dict(id="thm_tb11_K8_all415_no_Wneg", kind="theorem", status="proved",
  name="All 415 concentrated depth-4 K=8 signatures admit no W<0 realization; concentrated depth-4 K=8 semigroups satisfy W>=0 for all m",
  statement="The 415 K=8 signatures split as 191 forced-both + 224 nonforced. The 189 non-forced signatures with translation-family near-miss witnesses admit no W<0 realization (thm_tb11_K8_189_no_Wneg: 3,968 exact cases / 33,195 nodes / found=0). The other 226 signatures were already excluded for W<0 in accepted results/topheavy-beyond-5.md sec.6 / .ultramath/smxy17cya/m5 (191 forced-both: 66 bound A + 45 sharp D3 + 80 boundary; 35 nonforced: 29 deficit-1 + 6 V=0; 648 exact cases / 114,984,200 nodes / found=0 / canonical SHA e8c4cf1ff1cf4e69dc9d1fe73a0185d08e592bb153f1298463f5188087951486). Combined: 415/415 signatures excluded, 648+3,968=4,616 exact cases with found=0, hence every concentrated depth-4 numerical semigroup with K=8 satisfies W>=0 for all m.",
  depends_on=["thm_tb11_K8_189_no_Wneg","thm_tb5_K8_open115_no_Wneg"], refs=[],
  lean="research/topheavy-beyond-11/K8_189/src/verify_k8_189.py"),

 dict(id="check_tb11_d3_K8_189", kind="example", status="checked",
  name="Coordinator and D8 independent verification of K=8 189-signature completion",
  statement="Coordinator ran bash research/topheavy-beyond-11/K8_189/run_all.sh --saved-only (exit 0 ~2 s, ALL K8_189 VERIFICATION CHECKS PASSED, SHA256SUMS 163 files OK) and independently parsed all 32 shard files confirming 3,968/3,968 unique keys, exact idx%32 sets, D length 9, D[0]=1, sum(D)=nodes, leaves=found=0, total nodes=33,195, max 283, canonical SHA b266af75..., nonempty allowed groups 4,937 lines max 8 with nallow exact. D8 independent audit (scripts/audit_k8_189.py; parser updated by coordinator to final CASE8 grammar) re-derives inputs/sols/classification/reduction byte-identically and reports outputs unique=3968/3968 residual=0 nodes=33195 canonical_sha=b266af75... COMPLETE, controls A-E PASSED, K8_189_D8_AUDIT_PASSED. Member --full rerun 9m26s passed byte-identically.",
  depends_on=["thm_tb11_K8_189_no_Wneg","thm_tb11_K8_all415_no_Wneg"], refs=[],
  lean="research/topheavy-beyond-11/K8_189/run_all.sh"),

 dict(id="check_tb11_K7_p4ge2_wall", kind="example", status="checked",
  name="K=7 four signatures: exact wall for near-miss realizability at p4=2..5; p4>=6 open",
  statement="For the four K=7 signatures (0,26,71),(1,25,71),(2,27,76),(2,27,77) the inherited accepted search_nearmiss.cpp (byte-identical SHA 1cecc6aa2e8425ce960a2365961f9c730ada2472079de276444221f21770b5f0) was run single-threaded with no cap over all rho<=55-defect and p4=1..5: 140 cases total. p4=1 reproduces all 28 accepted m5 per-case node counts (10,886,489 nodes). New complete results p4=2: 28 cases 11,404,330 nodes; p4=3: 28 cases 11,946,665; p4=4: 28 cases 12,517,895; p4=5: 28 cases 13,105,080; p4=2..5 total 112/112 unique cases, 48,973,970 nodes, leaves=found=capped=0; total p4=1..5 140 cases / 59,860,459 nodes. Controls: pruned-vs-unpruned 78 K=3,4,5 signature counts matched; definition-level evaluator witness (1,26,72) m=860 rho=2 Delta=(428,438,452,456,502,503,506) p4=753 W0=-2 W=36895. Coordinator saved-only pass (logs/search hashes 36e8e580.../915ea626...); D8 independent audit K7_P4GE2_D8_AUDIT_PASSED. Exact verified wall: no near-miss realization for p4=2,3,4,5; p4>=6 remains open (no finite p4 bound proved; W0=defect-56+rho independent of p4).",
  depends_on=["thm_tb4_m5_K7_all_m_wilf"], refs=[],
  lean="research/topheavy-beyond-11/K7_p4ge2/scripts/verify_p4ge2.py"),

 dict(id="check_tb11_K12_audit", kind="example", status="checked",
  name="K=12 saved-data audit and fresh raw-stream reproduction exact (D5 items in D8_audit)",
  statement="D8 independent audit of saved D10 K=12 data (scripts/audit_k12_saved.py, log k12_saved_audit.log): 7,824 signatures / 711,686 tuples / 234,358,112 raw solutions = 2,247 forced-both + 5,577 nonforced; all six D10 file hashes + 7 D3 table hashes pinned; forced-both reduction bound A kills 195 (leaves 2052), sharp D3 kills 15 -> 2,037 signatures / 116,858 cases (p4 116,345/513) / 2,122,287 allowed lines max group 200; doc analyze_k D3_6 parse overestimate yields superset; exact-table strict subset same 2,037 sigs / 115,745 cases / 2,090,403 allowed lines; nonforced raw 391,621 -> D3gen 362,823 -> range 348,219 cases / 5,421 signatures (p4 319,407/28,345/467), re-derived independently and equal to saved JSON. Fresh K=12 raw stream reproduction complete in 59.0 s (scripts/audit_k12_stream.py, logs/k12_stream.sha256, k12_analyze.log): enum_abstract_stream 12 1 pipe gives stream SHA 70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79 exact, VALIDATED nsol=234358112 signatures=7824, FORCED 2247 NONFORCED 5577, and all six generated files byte-identical to D10 saved (all_tuples ad39b648..., signatures 51c5c283..., forced efa61ea0..., survD3 6c062bd3..., cases_full ef53e0ad..., allowed_full 3501a883...). Independent byte-exact re-derivation of D6/D7 search-ready files and engine audit pass (scripts/audit_k12_prereduced.py, audit_k12_engines.py).",
  depends_on=["check_tb10_d10_k11_k12_audit","lem_tb9_k10_nonforced_bounds"], refs=[],
  lean="research/topheavy-beyond-11/D8_audit/scripts/audit_k12_saved.py"),

 dict(id="check_tb11_K12_forced_wall", kind="example", status="checked",
  name="K=12 forced-both exact search verified wall: 104,845/116,858 completed, 12,013 residual",
  statement="K=12 forced-both package research/topheavy-beyond-11/K12_forced (D6/m6): canonical 2,037 signatures / 116,858 cases (p4 116,345/513, all dmax=0) / 2,122,287 allowed lines max group 200; search-ready cases SHA 3b3f951bdd8b32686fe6439b4d1ed3c6bca33a035fd4b5f1bfe6920a644e5e18, allowed SHA 3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d; engine search_k12_gen.cpp SHA 34734fa13b5f88e431fc68b7882f373e43b73f34cf6e0e30200b96c89c0f8c1c / binary 0a9764b4771850dfb3fe03e3ac3f062fe6a03b96c61ee103b6622396cc2adbc1 (minimal diff from D10 search_k11_gen, pruning unchanged; K11 101-case sample byte-identical, K11 brute 92-found controls exact, K12 brute m=14..24 rho<=4 zero). Verified saved state: 104,845/116,858 unique completed keys, residual 12,013 (exactly remaining a2>=14 rows; completed = all 104,647 rows with a2<=13 plus 198 heavy rows: 99 a2=14 + 68 a2=15 + 31 a2=16 of shard 0), nodes=64,660,040, leaves=found=capped=duplicates=foreign=0, 48/48 shards partial, 0 complete; canonical partial SHA ba7be51ba416e8ca012f91f2b2fc940ff734db31a615a2fcd8f8be9c8275f9b8; certificate SHA b595ec4112fbcfb0cc193587d6c291aa27a080b598e27abf101df2857cdb0e4e; verifier log SHA e16074605f92be1e8227d3e2fb26afbcdb1b81fd1fc8a9b9700e31303e4379b1. Coordinator ran run_all.sh --full (38.0 s exit 0, K12_RUN_ALL_PASSED) and D8 independent CASE12 parser confirms identical WALL counts/canonical SHA. NOT a complete exclusion: residual 12,013 heavy cases open.",
  depends_on=["check_tb11_K12_audit"], refs=[],
  lean="research/topheavy-beyond-11/K12_forced/scripts/verify_k12_forced.py"),

 dict(id="check_tb11_K12_nonforced_wall", kind="example", status="checked",
  name="K=12 non-forced exact search verified wall: 256,713/348,219 completed, 91,506 residual",
  statement="K=12 non-forced package research/topheavy-beyond-11/K12_nonforced (D7/m7): D10 reduce_nonforced.py 12 exact on own copy equals D10 audit/nonforced_k12_exact.json (raw 391,621 -> D3gen 362,823 -> range 348,219 cases / 5,421 sigs; p4 319,407/28,345/467); cases SHA e91c5770ccd2b78acce2ae4486ac9a73c302aa39ca5a68c5eb373e2ca442e516, allowed SHA 36c5fcb3f42354f76a093b051c85bf808dc28a8a1f4c8726088e41950848bb2c (12,041,709 lines, 348,219 groups, max group 367, dmax=78-min(a2+U)). Engine search_k12_gen.cpp SHA 9c75f42c994d514f77d735fe97a92472757715892841a5490c4c68c95b49f1da / binary 1ee8192fb2165b08566c8820b139cb6f48f971e7715a0fe56cff402e04ca31a1 (3-site diff from K11, controls: K11 5-line regression 178,436 nodes byte-identical; K12 brute tau=28 rho=1 516 valid subsets/9 signatures exact found counts 1,9,12,158,1,1,20,290,24 nodes 48,141; sample rerun). Verified saved state: unique_completed=256,713/348,219 (73.72%), residual=91,506, nodes=57,518,547, leaves=found=capped=0 in all saved lines; shards 00-02 complete, 03-31 partial (all 32 shards in certificate); canonical partial SHA 7cee4eea0aa28d7d57f32c561439945833e479f478ceedfb5d139767520efabc. Coordinator ran run_all.sh --full (32.1 s exit 0, K12_NONFORCED_CONTROLS_PASSED) and D8 independent CASE12 parser confirms identical WALL counts/canonical SHA. NOT a complete exclusion: residual 91,506 cases open.",
  depends_on=["check_tb11_K12_audit"], refs=[],
  lean="research/topheavy-beyond-11/K12_nonforced/scripts/verify_k12_nonforced.py"),

 dict(id="check_tb11_d8_integration", kind="example", status="checked",
  name="Beyond-XI independent audits, final integration and top-level manifest",
  statement="D8 audit package research/topheavy-beyond-11/D8_audit (m8 + coordinator completion): scripts audit_k12_saved.py, audit_k12_stream.py (fresh K12 stream reproduction 59 s, exact stream SHA 70dd041b...), audit_k12_prereduced.py, audit_k12_engines.py, audit_d1_q4_L34.py, audit_k6_general.py, audit_k7_p4ge2.py, audit_k8_189.py (parser refreshed to final CASE8 grammar; final audit COMPLETE 3968/3968 nodes=33195 canonical b266af75...), verify_case12_outputs.py (independent CASE12 parser matching D6 WALL 104,845/12,013 nodes 64,660,040 canonical ba7be51b... and D7 WALL 256,713/91,506 nodes 57,518,547 canonical 7cee4eea...), restore_inputs.py. Top-level research/topheavy-beyond-11/run_all.sh --saved-only restores inputs, runs D8 audit package, runs all per-direction saved verifiers (D1, K6, K8, K7, K12 forced/nonforced, L35..L39), regenerates and checks top-level SHA256SUMS; exit 0 with BEYOND11_RUN_ALL_PASSED and TOP_MANIFEST_OK. Coordinator verified D1 full rerun 394.4 s, K6 full 18.7 s, K7 saved-only, K8 saved-only + independent shard check, K12 forced/nonforced full runs, and L35..L39 saved-only; D8 manifest and top-level manifest regenerated after coordinator K8 parser update.",
  depends_on=["thm_tb11_q4_L_ge_40","thm_tb11_K6_general","thm_tb11_K8_all415_no_Wneg","check_tb11_K7_p4ge2_wall","check_tb11_K12_audit","check_tb11_K12_forced_wall","check_tb11_K12_nonforced_wall"], refs=[],
  lean="research/topheavy-beyond-11/run_all.sh"),
]

def main():
    lkpath = PATH + ".lock"
    with open(lkpath, "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        with open(PATH) as f:
            data = json.load(f)
        nodes = data["nodes"]
        idx = {n["id"]: i for i, n in enumerate(nodes)}
        added = updated = 0
        for nd in NEW:
            if nd["id"] in idx:
                nodes[idx[nd["id"]]] = nd
                updated += 1
            else:
                nodes.append(nd)
                idx[nd["id"]] = len(nodes) - 1
                added += 1
        fd, tmp = tempfile.mkstemp(dir=os.path.dirname(PATH), prefix=".axpath-", suffix=".tmp")
        with os.fdopen(fd, "w") as f:
            json.dump(data, f, indent=1, ensure_ascii=False)
            f.write("\n")
        os.replace(tmp, PATH)
        print("add_axiom_nodes_tb11: added=%d updated=%d total=%d" % (added, updated, len(nodes)))

if __name__ == "__main__":
    main()
