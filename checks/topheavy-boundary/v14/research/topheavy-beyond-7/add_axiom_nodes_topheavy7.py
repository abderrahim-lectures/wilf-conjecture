#!/usr/bin/env python3
"""Add topheavy-beyond-7 coordinator/accepted-member nodes under exclusive flock."""
import json, os, fcntl, tempfile

NEW = [
 dict(id="thm_tb7_q4_L_ge_32", kind="theorem", status="proved",
  name="Every minimal-depth counterexample at depth q=4 satisfies |L|>=32 (m5/D1)",
  statement="Cell (q,|L|)=(4,31) excluded. The accepted necessary-condition enumeration has 986,203 rows (SHA a21c73020f2920804ab79a3817bbe6b5adaa75f87b5e84a910a864f58c9d4bfc; canonical and independent enumerators byte-identical). 17,641 distinct LP keys = 17,384 exact Fraction LP Farkas certificates + 257 survivor keys; filtering gives 2,420 LP-survivor rows = 1,267 sharpened-window certificates + 1,153 sharp-feasible rows = 698 width certificates + 455 width-feasible rows. All certificates bad=0; all 455 rows have p_q=0 and W in [-18,-1]. Exact level-freezing search with only the audited future-multiset coverage pruning over all 455 rows gives nodes=20,667,527, leaves=0, valid=0, found=0, canonical SHA d452179a092ad4a675a5966db00edacdb304017ff4cdeb9cf39b72447b0800e8. Pruned/unpruned row-equal on 6,948 exhaustive q=4 m=5..10 signatures (valid=69,649) and 500 random m=11..40 signatures (valid=7,981). Combined with accepted L<=30 cells, every minimal-depth counterexample at q=4 has |L|>=32.",
  depends_on=["thm_tb6_q4_L_ge_31","thm_m6_hilbert_macaulay_lp_obstruction","lem_tb3_offset_window","lem_tb3_level_width_bound","lem_level_freezing_exact_search"],
  refs=[], lean="research/topheavy-beyond-7/D1_q4_L31/src/verify_all.py"),
 dict(id="check_tb7_d1_q4_L31", kind="example", status="checked",
  name="Coordinator exact verification of D1 (4,31) exclusion package",
  statement="Coordinator ran bash research/topheavy-beyond-7/D1_q4_L31/run_all.sh --saved-only (30.0 s, exit 0): D1_Q4_L31_VERIFY_PASSED, MANIFEST_OK files=60; all 17,384+1,267+698 exact Fraction certificates bad=0; exact partitions 17,641/2,420/1,153/455; all 455 final rows p_q=0 W in [-18,-1]. Independently reran build/search_q4 over all 455 rows: nodes=20,667,527 leaves=valid=found=0, all ROW lines identical to saved canonical log; enumerators/search_q4 byte-identical to accepted prior sources; controls row-equal.",
  depends_on=["thm_tb7_q4_L_ge_32"], refs=[], lean="research/topheavy-beyond-7/D1_q4_L31/run_all.sh"),

 dict(id="thm_tb7_q5_L_ge_38", kind="theorem", status="proved",
  name="Every minimal-depth counterexample at depth q=5 satisfies |L|>=38 (m3/D3)",
  statement="Cell (q,|L|)=(5,37) excluded. 9,799,395 rows (SHA 6137969dc6912c3242bef9f3c6434403714b24ebb8a8e63b2b497885da823a50; full Python reference byte-identical). 133,827 keys = 130,963 exact LP Farkas certificates + 2,864 survivor keys -> 43,649 LP-survivor rows (SHA 3314fa90aca3326961da7001c401871ca75e1d1a6f668fd639a36b76ba29d7f1) = 14,893 sharpened-window certificates + 28,756 sharp-feasible rows (SHA f26d6068b6c80f4f2f99edff37dcf7e63430cf3e1b708a1c9e285984f3c2595a) = 5,389 width certificates + 23,367 width-feasible rows (SHA 31feb65895b5d1ac32e544f57a74186b7cb5b1ca41e9e23e9293185cc3f35e78); width_fail empty. All 151,245 certificates bad=0. Exact search_v7 over all 23,367 rows in 94 chunks gives nodes=2,032,063,168, leaves=0, valid=0, found=0, canonical SHA 3323cca2c0b2e7dab2fa0c4e0c744677af68af5e75b23c700e6007d4fa7d4172, log SHA 66f1b1a35ffaad72cdcfa2d7c8517537fd71d7d476842813362aabac7d7279fe. Controls: 1,109+2,000+2,000 rows row-equal pruned/unpruned; actual L=37 50-row unpruned control 5,880,635,314 nodes vs v7 43,944 nodes both zero. Combined with accepted L<=36 at q=5, every minimal-depth counterexample at q=5 has |L|>=38.",
  depends_on=["thm_tb6_q5_L_ge_37","thm_m6_hilbert_macaulay_lp_obstruction","lem_tb3_offset_window","lem_tb3_level_width_bound","lem_level_freezing_exact_search","lem_tb5_search_v7_prunings"],
  refs=[], lean="research/topheavy-beyond-7/D3_q5_L37/scripts/verify_all.py"),
 dict(id="check_tb7_d3_q5_L37", kind="example", status="checked",
  name="Coordinator exact verification of D3 (5,37) exclusion package",
  statement="Coordinator ran bash research/topheavy-beyond-7/D3_q5_L37/run_all.sh (exit 0): enum L=37 recomputed SHA 6137969d..., L=36/35 accepted SHAs reproduced, L=25 C++=Python; verify_farkas 130,963 bad=0, sharp 14,893 bad=0, width 5,389 bad=0; audit partitions exact; search 23,367 rows / 2,032,063,168 nodes / zero result canonical SHA 3323cca2..., log SHA 66f1b1a3...; positive controls and actual L=37 50-row sample pass; D3_Q5_L37_VERIFY_PASSED, manifest 285 entries OK. Independent aggregation of 94 chunk logs matched rows/nodes/zeros.",
  depends_on=["thm_tb7_q5_L_ge_38"], refs=[], lean="research/topheavy-beyond-7/D3_q5_L37/run_all.sh"),

 dict(id="thm_tb7_q6_L_ge_41", kind="theorem", status="proved",
  name="Every minimal-depth counterexample at depth q=6 satisfies |L|>=41 (m6/D2)",
  statement="Cell (q,|L|)=(6,40) excluded. 10,602,412 rows (SHA 7bfc90fa0a00d064725112efe1bbb8abc687099c67c58b5d9be2298d65a80f55; enumerator reproduces accepted L=36..39 SHAs byte-identically; verify_rows_q6 bad=0 all rows). 206,673 keys = 200,324 LP certificates + 6,349 survivor keys -> 103,586 LP-survivor rows (SHA d928eae19f98150ce82146adbdf7dc540bc533fc176449dbae511d6a82af935d) = 45,280 sharp certificates + 58,306 sharp-feasible rows (SHA 34529252d640a4d97f5dd1c96273ca4db7be04752ea4ce15f16a920eecf92a1f) = 8,675 width certificates + 49,631 width-feasible rows (SHA 45f0c37f69e5866193f2f816c50766d88f5698dce95f1d03d9222ff753a147c0); width_fail empty. All certificates bad=0. Exact search_v7 over all 49,631 rows gives nodes=253,237,099, leaves=0, valid=0, found=0, canonical SHA 5c8b04f194abaf6ee3f6f951adbded4a5896aa1ca9adf0bbdd246f8750eb3457, log SHA d5ceed9f1fb354ca2b0c9c03e54a04f1cd3742c75adcb2366c6be0caff404155. Strict positive controls 1,109+2,000+2,000 row-equal. Combined with accepted L<=39 at q=6, every minimal-depth counterexample at q=6 has |L|>=41.",
  depends_on=["thm_tb6_q6_L_ge_40","thm_m6_hilbert_macaulay_lp_obstruction","lem_tb3_offset_window","lem_tb3_level_width_bound","lem_level_freezing_exact_search","lem_tb5_search_v7_prunings"],
  refs=[], lean="research/topheavy-beyond-7/D2_q6_L40/scripts/audit_q6_L40.py"),
 dict(id="check_tb7_d2_q6_L40", kind="example", status="checked",
  name="Coordinator exact verification of D2 (6,40) exclusion package",
  statement="Coordinator ran bash research/topheavy-beyond-7/D2_q6_L40/run_all.sh (exit 0): ENUM_OK L=36/37/38/39 accepted SHAs and L=40 regeneration SHA 7bfc90fa...; verify_rows_q6 bad=0 on 10,602,412 rows; verify_farkas 200,324 bad=0; sharp 45,280 bad=0; width 8,675 bad=0; strict controls pass; search rerun SEARCH_RERUN_PASSED rows=49,631 nodes=253,237,099 leaves=valid=found=0 canonical SHA 5c8b04f1...; exact partitions audit passed; SHA256SUMS 219 files OK; D2_Q6_L40_ALL_CHECKS_PASSED.",
  depends_on=["thm_tb7_q6_L_ge_41"], refs=[], lean="research/topheavy-beyond-7/D2_q6_L40/run_all.sh"),

 dict(id="thm_tb7_q7_L_ge_42", kind="theorem", status="proved",
  name="Every minimal-depth counterexample at depth q=7 satisfies |L|>=42 (m4/D4)",
  statement="Cell (q,|L|)=(7,41) excluded. 6,795,906 rows (SHA c19ddf4432c50c7713855d984051cafca35493b6ae4644398c795c662e29bce8) produced byte-identically by three independent enumerators and checked row-by-row by verify_rows; repTab overflow certificate max_slots=9 max_occ=7 max_bound=11440 at m=63,rho=27. Exact search_pruned (accepted m1 search_v7 with only OpenMP/ROW-driver patch; exact patch audit; source SHA 131d48d0...) over 136 deterministic 50,000-row shards gives nodes=3,587,827,937, leaves=0, valid=0, found=0. Positive controls 2,171 m<=15 (valid 3,276,991) + 1,350 m>15,e<=8 (valid 35,952) rows agree pruned/unpruned row-by-row; baseline (7,24) reproduces SHA and nodes 2,156/742. Combined with accepted L<=40 at q=7, every minimal-depth counterexample at q=7 has |L|>=42.",
  depends_on=["thm_tb6_q7_L_ge_41","lem_level_freezing_exact_search","lem_tb5_search_v7_prunings","lem_tb6_maxdec_proof_scope"],
  refs=[], lean="research/topheavy-beyond-7/D4/src/verify_all.py"),
 dict(id="check_tb7_d4_q7_L41", kind="example", status="checked",
  name="Coordinator exact verification of D4 (7,41) exclusion package",
  statement="Coordinator ran bash research/topheavy-beyond-7/D4/run_all.sh (339.3 s, exit 0): SOURCE_AUDIT_PASSED, enum_m7 and indep_enum_fast re-enumerated byte-identically (6,795,906 rows SHA c19ddf44...), VERIFY_ROWS PASS all rows, REP_BOUND PASS max_bound=11440, aggregate audit of 136 shard logs matched 3,587,827,937 nodes / zero result, rerun shards s000 and s013 exact (59,372,559 and 215,943,610 nodes), live controls row-equal, baseline reproduced; VERIFY_ALL_PASSED, manifest 171 entries OK.",
  depends_on=["thm_tb7_q7_L_ge_42"], refs=[], lean="research/topheavy-beyond-7/D4/run_all.sh"),

 dict(id="lem_tb7_k10_search_prunings", kind="lemma", status="proved",
  name="Sound prunings for the K=10 forced-both concentrated search (m7/D5)",
  statement="On top of the accepted search_k9_fast prunings (accepted lemmas for forced-both signatures with all pair sums distinct incl. doubles and disjoint from Delta/Bad_U), the K=10 batch search adds two sound necessary prunings. (i) Golomb-span lower bound: distinct pair sums including doubles imply all positive differences delta_j-delta_i are distinct (a collision gives delta_j+delta_k=delta_l+delta_i with distinct pair multisets), so for any t+1 future elements f_0<...<f_t, f_t-f_0>=C(t+1,2) and f_t>=next+t(t+1)/2; setting g_t>=LB_t and greedily skipping only forbidden values preserves g_t<=f_t componentwise for every feasible completion. (ii) Slot/matching bounds: current good V/W values can only become permanently bad as Delta,pair sums,triple sums grow (monotone badness), and each new final good triple value must be realized by a distinct future triple multiset whose g-sum is <= the value/its W-window lower bound while occupying a distinct currently free slot (V slots in (0,tau) with triCount=0, not Delta/pairMark; W slots in [tau,T) with triCount=0, not pairMark, and if s>=m then t=s-m in (0,tau) with triCount[t]=0 not Delta/pairMark); greedy decreasing-lower-bound interval matching gives maximum matching sizes M_V,M_W, hence V_final<=V_cur+M_V and W_final<=W_cur+M_W. Controls: 139 actual semigroups agree exactly on leaves AND found counts between new and baseline binary (new nodes 23,272 vs 24,292); 110 random search-reachable sets (K=8,9,10), 960 prefix checks, 0 violations; full 15,680-case output reproduced.",
  depends_on=["lem_tb6_k9_search_prunings"], refs=[],
  lean="research/topheavy-beyond-7/D5/scripts/search_k10_batch.cpp"),
 dict(id="thm_tb7_K10_forced775_no_Wneg", kind="theorem", status="proved",
  name="All 775 forced-both K=10 concentrated depth-4 signatures admit no W<0 realization (m7/D5)",
  statement="K=10 auxiliary stream independently re-validated: 13,144,005 solutions, 2,043 signatures, 775 forced-both (all g=alpha2+U=55,V>=1). Bound A kills 102; exact sharp D3 kills 16; remaining 657 signatures / 15,680 p4=0 rho-cases searched with search_k10_batch (exact, no cap): 2,251,290 nodes, leaves=0, found=0, max case 18,665 at (13,43,217),rho=2, canonical SHA 5c5cbf8e3598e81346ff4327d6cfa8795023a29619d740e4a9e79fba4b11cddf; all p4>=1 cases D3-killed (52 pmax>=1 signatures). Hence every one of the 775 forced-both K=10 signatures (and all p4>=1 cases) admits no W<0 realization; K=10 forced-both closed. K=10 nonforced and K>=11 remain open.",
  depends_on=["prop_tb6_K10_partial","lem_tb7_k10_search_prunings"], refs=[],
  lean="research/topheavy-beyond-7/D5/scripts/verify_k10_full.py"),
 dict(id="check_tb7_d5_k10", kind="example", status="checked",
  name="Coordinator exact verification of D5 complete K=10 forced-both exclusion",
  statement="Coordinator audited the two new pruning proofs, rebuilt sources (binaries byte-identical), ran verify_k10_full.py in isolated copy (all 6 steps pass: 13,144,005 aux/2,043 sigs/775 forced/102+16 kills/657 sigs 15,680 p4=0 cases; canonical 2,251,290 nodes zero leaves/found no cap SHA 5c5cbf8e...; 174-case sample rerun identical), independently reran all 15,680 cases from scratch with the rebuilt batch binary (2 shards) reproducing the canonical file byte-identically SHA 5c5cbf8e..., and confirmed 139 controls agree on leaves AND found (new 23,272 vs baseline 24,292 nodes).",
  depends_on=["thm_tb7_K10_forced775_no_Wneg"], refs=[], lean="research/topheavy-beyond-7/D5/run_all.sh"),

 dict(id="lem_tb7_k9_nonforced_bounds", kind="lemma", status="proved",
  name="Elementary K=9 nonforced bounds and reduction (m8/D6; corrected Lemma 3 proof)",
  statement="For K=9 concentrated depth-4 signatures, with g=alpha2+U and loss=45-g=coll+inD_low+badHigh: (Lemma 1) number LP of pair multisets with sum<tau satisfies alpha2<=LP<=A:=alpha2+loss. (Lemma 2, V>=1) with m_up=max(0,9-alpha2-loss), b0=floor(2tau/3)+1, L=T-3b0, W<=165-C(m_up+2,3)-V+min(C(m_up+2,3),max(0,L)). (Lemma 3) every tuple has W<=max(0,min(T-1,3tau-6)-max(tau,3e1)+1) and e1>=ceil(tau/2) if A=0 else e1>=max(1,10-A). Corrected proof of the e1 bound: split on LP; if LP=0 then all pair sums>=tau, e1>=ceil(tau/2), and 9 distinct elements in [e1,tau-2] force tau-1-e1>=9 hence tau>=20 and e1>=10>=10-A (A>=0); if LP>=1 then 2e1<tau and the diagonal plus pairs {e1,e_j} with e_j<tau-e1 give LP>=10-e1, so LP<=A yields e1>=10-A. Reduction: raw nonforced W<0 cases 17,305 (538 sigs) = 16,598 p4=0 + 707 p4=1; D3gen filter leaves 16,001 cases/513 sigs (eliminates 1,304 cases/25 sigs); range bound leaves 13,829 cases/483 sigs (13,434 p4=0 + 395 p4=1; eliminates 2,172 cases/30 sigs; total 3,476/55).",
  depends_on=["lem_tb6_k9_search_prunings"], refs=[],
  lean="research/topheavy-beyond-7/D6/scripts/make_reduction.py"),
 dict(id="thm_tb7_K9_nonforced_p4ge1_no_Wneg", kind="theorem", status="proved",
  name="Every K=9 concentrated depth-4 signature admits no W<0 realization with p4>=1 (m8/D6)",
  statement="Exact audit of sols_k9.txt (SHA 27f3f975...): 2,655,082 auxiliary solutions, 941 signatures, 403 forced-both (excluded all p4 by thm_tb6_K9_forced403_no_Wneg), 538 nonforced (1,704,593 raw solutions; pmax 497x0, 41x1; all p4>=2 impossible). After the elementary D3gen+range reduction to 13,829 cases, the p4=1 slice has 395 cases / 29 signatures, all searched with search_k9_gen (exact integer, no cap): 3,893,542 nodes, leaves=0, found=0, max case 69,630 nodes, canonical SHA be61ba90a410764c371164688669d6ec68dd9cbd8c1d2c10064e45b0982c1d61; 395/395 keys covered. Hence all 941 K=9 concentrated depth-4 signatures admit no W<0 realization with p4>=1. The 483 nonforced signatures / 13,434 p4=0 reduced cases remain open (wall), no exclusion claimed; 5-case pilot 6,734,177 nodes leaves=found=0 saved. Controls: 124 brute groups/2,552 realizations exact found match, 23 tight actual semigroups found>=1 and inherited search_k agrees, 4 reduced p4=1 cross-checks found=0.",
  depends_on=["thm_tb6_K9_forced403_no_Wneg","lem_tb7_k9_nonforced_bounds"], refs=[],
  lean="research/topheavy-beyond-7/D6/scripts/verify_all.py"),
 dict(id="check_tb7_d6_k9", kind="example", status="checked",
  name="Coordinator exact verification of D6 K=9 nonforced package",
  statement="Coordinator ran bash research/topheavy-beyond-7/D6/run_all.sh --verify (exit 0): canonical reduction regenerated byte-identically, D6_VERIFY_PASSED, D6_CONTROLS_PASSED (124 groups/2552 realizations, 23 tight actual, 4 crosschecks), D6_ALL_CHECKS_PASSED; independently reran all 395 p4>=1 cases with search_k9_gen producing byte-identical output SHA be61ba90... (3,893,542 nodes zero); audited make_reduction and Lemmas 1-3, sent back once for corrected Lemma 3 proof (old sentence A>0=>LP>=1 false; LP=0/LP>=1 split) and corrected case-count table (17,305 raw = 16,598+707, 16,001/513 after D3gen, 13,829/483 after range, total 3,476 cases/55 sigs); updated REPORT SHA 9ade6ccb... and SHA256SUMS verified. Random Python check of Lemmas 1-3 on 5,000 sets/rho found 0 violations.",
  depends_on=["thm_tb7_K9_nonforced_p4ge1_no_Wneg","lem_tb7_k9_nonforced_bounds"], refs=[], lean="research/topheavy-beyond-7/D6/run_all.sh"),
 dict(id="open_tb7_k9_p4zero_residual", kind="conjecture", status="open",
  name="Open wall: K=9 nonforced p4=0 residual (483 signatures / 13,434 reduced cases)",
  statement="After the accepted D3gen+range reduction, 483 nonforced K=9 concentrated depth-4 signatures / 13,434 p4=0 rho-cases (dmax distribution {0:5930,1:4968,2:1813,3:573,4:132,5:18}) remain open for W<0 realizability. Exact reduced case data cases_genD3R.txt (SHA 54833c4c...) and allowed_genD3R.txt (SHA f959195c...) with verifier and resumable driver are saved in research/topheavy-beyond-7/D6; 5-case pilot outputs/p4zero_pilot_heavy.txt (6,734,177 nodes, leaves=found=0, not an exclusion claim). No claim is made for these cases.",
  depends_on=["lem_tb7_k9_nonforced_bounds","thm_tb7_K9_nonforced_p4ge1_no_Wneg"], refs=[]),

 dict(id="thm_tb7_direct_kunz_m37_q789", kind="theorem", status="proved",
  name="Direct Kunz search excludes m=37 at q=7,8,9 (m2/D7)",
  statement="Exact fixed-(q,m) enumeration with accepted gen_rows_stream and independent verify_rows plus exact fast_search mode 1 in 500,000-row shards certifies: q=7 2,660,524 rows (SHA f5a36a9fd067501b96a38c461329664822ed6fb62d145c189106e118eec2558b), 6 shards, 1,087,013,860 nodes; q=8 10,801,768 rows (SHA b1b6fcfa68a063745441f8381c81d435bbb8d73f36c3d687ef94d4740f3590cb), 22 shards, 3,015,359,821 nodes; q=9 42,600,955 rows (SHA f3fa466e2824772fc39c3498f088380ed4dbd26bcc0ff718cc64745b47bbc253), 86 shards, 8,894,836,897 nodes. Total 56,063,247 rows, 114 shards, 12,997,210,578 nodes, every shard log leaves=valid=found=0. Sources/binaries byte-identical to accepted D6; enumerator cross-checks EQUAL; positive controls mode0=mode1=noblev per row. Hence no minimal-depth counterexample at (7,37),(8,37),(9,37); with prior box, every semigroup with 7<=q<=9 and m<=37 has W>=0 (and q=10,m<=36 with D8).",
  depends_on=["thm_tb6_direct_kunz_m_le_35_m36_q789","lem_tb5_fast_search_prunings","lem_tb6_maxdec_proof_scope","lem_level_freezing_exact_search"],
  refs=[], lean="research/topheavy-beyond-7/D7_m37/verify.py"),
 dict(id="check_tb7_d7_m37", kind="example", status="checked",
  name="Coordinator exact verification of D7 m=37 direct Kunz package",
  statement="Coordinator ran bash research/topheavy-beyond-7/D7_m37/run_all.sh (exit 0): source/binary SHA equal to accepted D6; m37 q7/q8/q9 OK; FULL rows=56,063,247 nodes=12,997,210,578 shards=114 leaves=valid=found=0; enumerator cross-checks OK; positive controls mode0=mode1=noblev per row; VERIFY_D7_ALL_PASSED (including --deep shard rehash). Independent aggregation matched 6+22+86 shards, exact row-list SHAs and zero results.",
  depends_on=["thm_tb7_direct_kunz_m37_q789"], refs=[], lean="research/topheavy-beyond-7/D7_m37/run_all.sh"),

 dict(id="thm_tb7_direct_kunz_m36_q10", kind="theorem", status="proved",
  name="Direct Kunz cell (q,m)=(10,36) complete and excluded (m1/D8)",
  statement="All necessary-condition rows for q=10,m=36 generated by accepted gen_rows_stream 10 36 30: 98,753,235 rows (6,091,796,570 bytes, SHA 8290b6bfcf664afdcd3e77a41eb96450102b7a51ae63ae46eebd55d6c3c4ada7); independently row-verified VERIFY_ROWS PASS q=10 rows=98753235 bad=0. Deterministic 198 shards (197x500,000 + 253,235) searched by accepted fast_search mode 1, no cap: 13,426,025,480 nodes, leaves=0, valid=0, found=0, all 198 DONE lines exact, canonical log SHA 4daf7d0b842f47df64e8843b75eeeeb3407cb7a30d02df97f4c3ebbbcb28a932; sample s_0000 rerun exact (14,020,512 nodes); controls mode0/mode1/noblev agree per row on 3,490+100 genuine semigroups. Sources/binaries byte-identical to accepted D6. Hence no minimal-depth counterexample at (10,36), and combined with prior and D7 the direct Kunz box q=7..10,m<=36 plus q=7,8,9,m=37 is complete.",
  depends_on=["thm_tb6_direct_kunz_m_le_35_m36_q789","thm_tb7_direct_kunz_m37_q789","lem_tb5_fast_search_prunings","lem_tb6_maxdec_proof_scope","lem_level_freezing_exact_search"],
  refs=[], lean="research/topheavy-beyond-7/D8_m36_q10/verify.py"),
 dict(id="check_tb7_d8_m36_q10", kind="example", status="checked",
  name="Coordinator exact verification of D8 (10,36) direct Kunz package",
  statement="Coordinator ran bash research/topheavy-beyond-7/D8_m36_q10/run_all.sh (exit 0): SOURCE/BINARY SHA OK and equal to D6; ROW LIST OK rows=98,753,235 shards=198 sha=8290b6bf... bytes=6,091,796,570; VERIFY_ROWS LOG OK; SEARCH LOGS OK nodes=13,426,025,480 canonical_sha=4daf7d0b...; SAMPLE SHARD RERUN OK s_0000 nodes=14,020,512; POSITIVE CONTROLS OK; VERIFY_D8_ALL_PASSED. Independent aggregation of all 198 logs reproduced exact totals, chunk sizes, zeros, max shard s_0173=367,952,426 nodes; package SHA256SUMS OK.",
  depends_on=["thm_tb7_direct_kunz_m36_q10"], refs=[], lean="research/topheavy-beyond-7/D8_m36_q10/run_all.sh"),
]

def main():
    lock = ".scratch/axiom-path-topheavy7.lock"
    os.makedirs(".scratch", exist_ok=True)
    with open(lock, "w") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        path = "axiom-path/axiom-path.json"
        d = json.load(open(path))
        nodes = d["nodes"]
        have = {n["id"] for n in nodes}
        added = 0
        for n in NEW:
            if n["id"] not in have:
                nodes.append(n); added += 1
            else:
                for i, old in enumerate(nodes):
                    if old["id"] == n["id"]:
                        nodes[i] = n; break
        fd, tmp = tempfile.mkstemp(dir="axiom-path", prefix=".axiom-path.", suffix=".json")
        with os.fdopen(fd, "w") as out:
            json.dump(d, out, indent=1, ensure_ascii=False)
            out.write("\n")
        os.replace(tmp, path)
        print(f"added {added} nodes; total {len(nodes)}")

if __name__ == "__main__":
    main()
