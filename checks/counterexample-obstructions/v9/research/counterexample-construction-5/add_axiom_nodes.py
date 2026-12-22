#!/usr/bin/env python3
"""Append counterexample-construction-5 nodes to axiom-path under flock.

Idempotent: rerunning replaces nodes with matching ids.  Concurrent sessions
may edit the shared file; we always re-read it under the lock and filter
dependencies to existing/new ids.
"""
import fcntl, json, os, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AP = ROOT / "axiom-path"
JSON = AP / "axiom-path.json"
LOCK = AP / ".axiom-path.lock"

NODES = [
 # ---------------- m8: dual additive closure t=27..29 ----------------
 dict(id="thm_m8_sparse_q41_L_3q29", kind="theorem", status="proved",
  name="Sparse Wilf theorem |L|<=3q+29 for q>=41 (swarm smxym6ggh, m8)",
  statement="Every numerical semigroup S with q(S)>=41 and |L(S)|<=3q+29 satisfies W=e|L|-c>=0; equivalently every counterexample with q>=41 has |L|>=3q+30. Extends thm_m7_sparse_q41_L_3q26 through t=|L|-3q=27,28,29. Proof: order-3 coset covering bound D<=2m/3-1; involution parity lemma; exact B_match max-flow; exact small-q survivor kills; repaired A1=1 k=3 branch. Counts: k=2 dominance-failing eventual shapes 33307/43124/55516; k=2 df counted shapes 3507107060/6972505344/8183073770 with 112937/147344/178784 closure-failing shapes checked and B4-killed (0 survivors); k=2 dominance-holding all closure-holding; t=29 four residual SAT jobs with 83 saved CNFs (re-solved UNSAT by cadical and kissat), plus t=28/29 small-q survivors settled by closure/B_match/parity; 0 SAT. Verifiers verify_t27.py and verify_t28_t29.py exit 0 (coordinator reran, outputs byte-identical). First open layer after this package alone is t=30.",
  depends_on=["thm_m7_sparse_q41_L_3q26","def_W0","def_apery","def_depth"],
  refs=["KliemStump2022","Eliahou2020"], lean=".ultramath/smxym6ggh/m8/verify_t27.py"),
 dict(id="lem_m8_order3_coset_covering", kind="lemma", status="proved",
  name="Order-3 coset covering bound D<=2m/3-1 (m8)",
  statement="Let S have deficits d_r, q=ceil(c/m), with mathcal L={r:2d_r>=q-1}={u,v}, d_u=q-A1, d_v=q-A2, all other deficits <=M, and q-A1-A2-1>M, q-2A1-1>M. Then 3|m, {u,v}={m/3,2m/3}, and D=#{r:w_r in S*+S*}<=2m/3-1. Proof: order-3 closure forces u+v=0, 2u=v mod m, 3|m; every decomposable target has source in {u,v}; on each nonzero coset of H={0,u,v} a predecessor map on 3 elements has a positive-weight periodic orbit if all three decompose, giving 0>0; on H at most one of u,v decomposes (det [[1,-2],[-2,1]]=-3). Hence D<=2(m/3-1)+1=2m/3-1.",
  depends_on=["thm_m8_sparse_q41_L_3q29"], refs=[], lean=".ultramath/smxym6ggh/m8/verify_t27.py"),
 dict(id="lem_m8_involution_parity", kind="lemma", status="proved",
  name="Involution parity obstruction at even m (m8)",
  statement="If the largest deficit d_u=q-A1 is unique, all other deficits are <=M with q-2A1-1>M, then m is even and u=m/2. If P={other deficit values >=theta} has odd cardinality and v-A1-1>=theta for all v in P, then no valid Kunz vector with that deficit shape exists at this m: +u maps C_P (residues carrying values in P) into itself, contradicting odd cardinality under a fixed-point-free involution.",
  depends_on=["thm_m8_sparse_q41_L_3q29"], refs=[], lean=".ultramath/smxym6ggh/m8/verify_t28_t29.py"),
 dict(id="lem_m8_a1_k3_repair", kind="lemma", status="proved",
  name="Repair of prior m7 A1=1 k=3 dominance-failing enumeration",
  statement="The prior summary-branches smallq_branches.cpp run_k3 starts A1=2 and omitted the A1=1 k=3 dominance-failing branch. Exact enumeration: cases 36,75,142,252,426,693,1093,1680,2526 for t=18..26; only one B4-negative survivor at t=26, q=41 A=(1,2,21) mu=(2,2,1^5), bad m={22}, killed by order-3 closure (3|m, 3 does not divide 22). For t=27/28/29 the omitted branch has 3727/5409/7736 cases and 5/14/39 B4-survivors, all killed by closure/flow/A1 obstruction lemma. Prior t<=26 theorem unchanged.",
  depends_on=["thm_m7_sparse_q41_L_3q26"], refs=[], lean=".ultramath/smxym6ggh/m8/verify_t28_t29.py"),
 dict(id="check_m8_t27_t28_t29_verify", kind="example", status="checked",
  name="Exact verification of sparse layers t=27,28,29 (m8)",
  statement="Coordinator re-ran verify_t27.py and verify_t28_t29.py: exit 0, outputs byte-identical to saved verify_t27.out/verify_t28_t29.out. Checks admissibility, order-3 residue algebra, five-subset lemma, k=1 exact Fraction bounds, k=2 df scans (3507107060/6972505344/8183073770 shapes; 112937/147344/178784 checked closure-failing, all B4-killed), k=2 dh scans, all small-q survivors, 83 saved Kunz CNFs for t=29 jobs re-solved UNSAT by cadical195 and kissat404, A1=1 branch; audit_kunz_sat.py 124 actual semigroups; SHA256SUMS 103/103 OK; sq_t27/28/29.out byte-identical to m7 saved outputs.",
  depends_on=["thm_m8_sparse_q41_L_3q29"], refs=[], lean=".ultramath/smxym6ggh/m8/verify_t28_t29.py"),
 # ---------------- m4: LRAT certificate layer ----------------
 dict(id="check_m4_q9_lrat_manifest", kind="example", status="checked",
  name="Proof-producing LRAT certificate layer for q=9 carry-form CNFs (m4)",
  statement="Deterministic CNF rebuild from sweep records, CaDiCaL 2.1.2 --lrat proofs, standalone C++ LRAT checker (RUP + RAT groups, active deletions, ID hygiene, final empty clause), independent pure-Python RUP checker, SHA-256 manifest. Verified 500-entry stratified manifest across Delta=37..41: 391 VERIFIED_UNSAT (215,417,420 proof bytes; 1,507,398 RUP additions, 0 RAT) checked by both checkers; 109 EMPTY_PRESAT; all 1,437 available pre-SAT-empty records rebuilt empty; kissat404 cross-check 391/391 UNSAT; self-tests reject six corrupt variants; SAT branch decoded and raw-checked. Coordinator reran run_all.sh exit 0 with failures=0.",
  depends_on=["thm_m2_q9_pq1_L_ge_48"], refs=[], lean=".ultramath/smxym6ggh/m4/run_all.sh"),
 # ---------------- m1: q=9 level closure filter ----------------
 dict(id="lem_m1_level_closure_necessity", kind="lemma", status="proved",
  name="Level-closure necessity and global/regional CNF relaxations for q=9 p_q=1 (m1)",
  statement="For a numerical semigroup with q=9, p_q=1, levels l_r=k_r+eps_r satisfy l_r in [1+eps_r,9], l_{r*}=9, exact multiplicities n_u=mult(9-u) (u<=8), n_9=alpha_q+1, and carry Kunz inequalities l_t<=l_r+l_s+kappa(r,s). Dropping rho/eps/kappa gives global closure l_t<=l_r+l_s+1 with the same multiplicities; fixing rho keeps exact epsilon and kappa (regional closure). Both are necessary conditions, so UNSAT is a sound obstruction. Exact sweep at Delta=41: 13,572 hits (11,014 partitions, 286,875 (hit,rho) calls); global closure UNSAT 2,973 hits = 68,041 calls, SAT 10,599 hits. Coordinator --full rerun exit 0: all 13,572 CNF SHA rebuilt, all 2,973 U re-solved UNSAT by kissat404 (rebuilt and saved explicit CNFs).",
  depends_on=["thm_m3_q9_pq1_L_ge_46","def_apery","def_W0"], refs=[], lean=".ultramath/smxym6ggh/m1/scripts/verify_closure_delta41.py"),
 dict(id="lem_m1_cumulative_kneser_q9", kind="lemma", status="proved",
  name="Cumulative Kneser filter from global level closure (m1)",
  statement="With T_k={r:l_r<=k}, N_k=sum_{u<=k} n_u, global closure implies T_a+T_b subset {0} union T_{a+b+1}; for every d|m, Kneser gives d(ceil(N_a/d)+ceil(N_b/d)-1)<=N_{a+b+1}+1. At Delta=41 this exact arithmetic test refutes 292 hits / 7,765 calls.",
  depends_on=["lem_m1_level_closure_necessity"], refs=[], lean=".ultramath/smxym6ggh/m1/scripts/kneser_filter.py"),
 dict(id="lem_m1_reflection_level_bound", kind="lemma", status="proved",
  name="Reflection duality level lower bound (m1)",
  statement="For r'=(r*-r) mod m, r nonzero with r' nonzero, w_r+w_{r'}=w_{r*}+m h_r with h_r>=0, equivalently l_r+l_{r'}>=q if r,r'<=r*, else >=q+1. Verified on all 111,775 actual q=9 p_q=1 Kunz vectors with m<=8, zero violations; adds clauses to regional closure.",
  depends_on=["lem_m1_level_closure_necessity"], refs=[], lean=".ultramath/smxym6ggh/m1/scripts/enumerate_q9_kunz.py"),
 dict(id="check_m1_global_closure_delta41", kind="example", status="checked",
  name="Exact global-closure sweep at Delta=41 (m1)",
  statement="verify_closure_delta41.py exit 0 (quick 65.8s; full 2286.4s coordinator rerun): 13,572 certificate records complete; U=2,973 hits/68,041 calls, S=10,599; 13,572 rebuilt CNF SHA matches; all 2,973 U re-solved UNSAT with kissat404 from both rebuilt CNFs and saved explicit U CNFs; Kneser 292 hits/7765 calls; regional sample 100 calls reproduced (21 R-UNSAT, 1 extra reflection-UNSAT); exhaustive q=9 Kunz counts m=4..7; barrier families k=1..20.",
  depends_on=["lem_m1_level_closure_necessity"], refs=[], lean=".ultramath/smxym6ggh/m1/scripts/verify_closure_delta41.py"),
 dict(id="thm_m1_barrier_q9_formal_family", kind="theorem", status="proved",
  name="Infinite formal-hit families passing global and regional closure (m1)",
  statement="For every k>=1, lambda_k={1:10k,2:5k,3:10k,4:10k,5:k,6:10k,7:3k,8:2k} with h=51k, Delta=192k, n=15k, alpha_q=390k^2, m=390k^2+51k+2 satisfies all Theorem 3.5.3 formal conditions and global closure (explicit interval coloring N=(2,5,15,16,26,36,41,51)k); a second family lambda'_k={1:9k,2:7k,3:2k,4:4k,5:2k,6:7k}, h=31k, Delta=97k, n=9k+1, alpha_q=100k^2, m=100k^2+31k+2, rho=0 is even regionally closure-SAT. Hence formal scan, global closure and regional closure alone cannot bound Delta. Exact polynomial/interval verification for k=1..20 plus monotone quadratic identities valid for all k>=1.",
  depends_on=["lem_m1_level_closure_necessity"], refs=[], lean=".ultramath/smxym6ggh/m1/scripts/closure_barrier.py"),
 # ---------------- m5: adversarial constructions and settlement ----------------
 dict(id="check_m5_t27_survivors_verify", kind="example", status="checked",
  name="Exact kill of t=27 K3_SURV and K4DH_SURV (m5)",
  statement="K3_SURV q=41 A=(2,2,21) mu=(3,2,2,1,1,1,1): h=10, Pany=15, bad_m={20}, order-3 closure forces 3|m and 3 does not divide 20; m>=21 gives W>=39. K4DH_SURV q=41 A=(2,20,20,21) mu=(2,1^6): h=11, Pany=15, bad_m={20}; at m=20 exact B_match max-flow is 14 (two (21,39) occurrences target unique value-20 residue), so W>=80+rho>0. Admissibility cross-checked on 39,380 triples.",
  depends_on=["thm_m7_sparse_q41_L_3q26"], refs=[], lean=".ultramath/smxym6ggh/m5/scripts/verify_t27_survivors.py"),
 dict(id="check_m5_live_settle_t272829_certs", kind="example", status="checked",
  name="Complete non-k5 small-q survivor settlement t=27,28,29 (m5)",
  statement="272 saved DIMACS CNFs rebuilt/text/SHA matched and re-solved UNSAT by cadical195; 38 closure kills, 539 rho-calls killed by exact B_match max-flow, 1 pre-SAT empty, 0 SAT; K5 families F1..F4 killed by 15,504-subset five-subset lemma in Z/21Z; total 273 records verified. Counts: t27 2 shapes/2 rows/1 closure/19B/0 UNSAT; t28 14/15/7/134B/19 UNSAT; t29 50/63/30/386B/1 empty/253 UNSAT. Coordinator reran verify_m5.py exit 0, output identical except wall time; SHA256SUMS 345/345 OK.",
  depends_on=["thm_m8_sparse_q41_L_3q29"], refs=[], lean=".ultramath/smxym6ggh/m5/scripts/verify_live_settle.py"),
 dict(id="ex_m5_t27_cycle_bound_sharpness", kind="example", status="checked",
  name="Actual semigroups attaining D=2m/3-1 at sparse t=27 (m5)",
  statement="Raw Apéry-level verified semigroups at m=33, q=41, t=27 (Delta=109, ell=150), rho=0,1,2, deficit profile A=(1,2), mu=(2^10,1^10): e=12, D=21=2m/3-1, c=1353-rho, W=447+rho. Certifies sharpness of the order-3 coset/cycle bound D<=2m/3-1 on an actual semigroup.",
  depends_on=["lem_m8_order3_coset_covering"], refs=[], lean=".ultramath/smxym6ggh/m5/certs/t27_worst_witness.json"),
 dict(id="ex_m5_q9_delta41_semigroups", kind="example", status="checked",
  name="Nine actual q=9 p_q=1 Delta=41 semigroups (m5)",
  statement="Global Kunz SAT constructed nine actual numerical semigroups with q=9, p_q=1, |L|=50 (Delta=41): m=34 (rho=0..5), m=35 (rho=0,2), m=36 (rho=0); each raw Apéry verified (Kunz inequalities, c=9m-rho, ell=50, primitives from actual w_r+w_s=w_t, e, D, W=e*ell-c=m*Delta+rho-D*(q+Delta)); all W>0, minimum W=535 at m=35,rho=0. Shows the open layer is nonempty constructively; no W<0 witness found.",
  depends_on=["lem_m1_level_closure_necessity"], refs=[], lean=".ultramath/smxym6ggh/m5/certs/q9_delta41_examples.json"),
 # ---------------- m6: audit and Lean formalization ----------------
 dict(id="lem_m6_wilf_identity_lean", kind="lemma", status="proved",
  name="Wilf identity in deficit form (Lean, m6)",
  statement="Lean theorem SparseAudit.wilf_identity: for integers, e=m-D, ell=q+Delta, c=q*m-rho implies e*ell-c=m*Delta+rho-D*(q+Delta). Axioms [propext, Quot.sound] only. Part of independent Lean audit package.",
  depends_on=["def_W0","def_apery"], refs=[], lean=".ultramath/smxym6ggh/m6/SparseAudit.lean"),
 dict(id="lem_m6_order3_closure_lean", kind="lemma", status="proved",
  name="Order-3 closure arithmetic and residue conclusion (Lean, m6)",
  statement="Lean theorems SparseAudit.order3_closure and order3_closure_dvd: deficits d on nonzero residues with Kunz lower bound d((i+j) mod m)>=d_i+d_j-q-1; two distinct residues with deficits q-A1, q-A2 and all others <=M; if q-A1-A2-1>M and q-2A1-1>M then there exists t>0 with m=3t and {u,v}={t,2t}. Axioms [propext, Classical.choice, Quot.sound] only.",
  depends_on=["lem_m8_order3_coset_covering"], refs=[], lean=".ultramath/smxym6ggh/m6/SparseAudit.lean"),
 dict(id="lem_m6_k3_t27_m20_infeasible_lean", kind="lemma", status="proved",
  name="Exact t=27 K3 m=20 infeasibility in Lean (m6)",
  statement="Lean theorem SparseAudit.k3_t27_m20_infeasible, standard axioms only; complements the exact t=27 K3 closure kill at m=20.",
  depends_on=["check_m5_t27_survivors_verify"], refs=[], lean=".ultramath/smxym6ggh/m6/SparseAudit.lean"),
 dict(id="lem_m6_cycle_identities_lean", kind="lemma", status="proved",
  name="Order-3 cycle identities in Lean (m6)",
  statement="Lean theorems SparseAudit.cycle_u_identities, cycle_v_identities, cycle_mixed_identities, no_cycle_equality (axioms propext etc.) formalize the uniform cycle-bound arithmetic.",
  depends_on=["lem_m8_order3_coset_covering"], refs=[], lean=".ultramath/smxym6ggh/m6/SparseAudit.lean"),
 dict(id="lem_m6_five_subset_sum_lemma_lean", kind="lemma", status="proved",
  name="Five-subset sum lemma in Z/21Z in Lean (m6)",
  statement="Lean theorem SparseAudit.five_subset_sum_lemma: no 5-subset of nonzero residues mod 21 has its 15 unordered sums distinct, nonzero and disjoint from S. Proved by native_decide (documented reflection axiom SparseAudit.five_subset_sum_lemma._native.native_decide.ax_1_1); also independently verified by exact Python enumeration of 15,504 subsets.",
  depends_on=["check_m5_t27_survivors_verify"], refs=[], lean=".ultramath/smxym6ggh/m6/FiveSubset.lean"),
 dict(id="check_m6_d2_outputs_audit", kind="example", status="checked",
  name="Independent audit of classifier/scan/DP outputs for t=27..30 (m6)",
  statement="audit_d2.py recomputed classifier pair counts for 33,307/43,124/55,516 rows (t=27..29) plus stabilised 3|m pair sets 65,067/86,475/113,875; dp_input matches; fast_scan_t27 2,349,890 rows, 32,023 active shapes, 64,309 pairs all checked; dp_t27/28/29 rows 65,067/86,475/113,875 all maxD<=2m/3; DH jobs 525/859/1,388 all valid; 435,371 stabilised rows closure-validated. Coordinator reran run_all.sh exit 0; all audit steps pass (dp_t28/29 newly available also checked).",
  depends_on=["check_m8_t27_t28_t29_verify"], refs=[], lean=".ultramath/smxym6ggh/m6/audit_d2.py"),
 dict(id="check_m6_t2829_kunz_sat_audit", kind="example", status="checked",
  name="Independent t=28/29 survivor Kunz-SAT audit (m6)",
  statement="Fresh exact Kunz CNF validated on all 6,135 valid Kunz vectors m=4..7, q=2..5 (6,063 positive-deficit bidirectional tests); all 49 kept (survivor,bad m) rows for t=28/29 (12+37 tasks) checked for every rho: 953 calls = 945 UNSAT + 8 pre-SAT empty, 0 SAT, 0 MODEL_BAD. Coordinator reran run_all.sh exit 0.",
  depends_on=["check_m8_t27_t28_t29_verify"], refs=[], lean=".ultramath/smxym6ggh/m6/audit_t28_29_sat.py"),
 dict(id="check_m6_a1_k3_repair", kind="example", status="checked",
  name="Independent A1=1 k=3 dominance-failing branch audit and prior repair (m6)",
  statement="audit_a1_k3.py independently confirms prior t<=26 has one A1=1 B4 survivor at t=26 killed by order-3 closure; t=27/28/29 branch cases 3727/5409/7736 with 5/14/39 B4-survivors all killed after closure by flow (unkilled=0). Coordinator reran run_all.sh exit 0.",
  depends_on=["lem_m8_a1_k3_repair"], refs=[], lean=".ultramath/smxym6ggh/m6/audit_a1_k3.py"),
 dict(id="check_m6_cycle_bound_instantiation", kind="example", status="checked",
  name="Cycle-bound instantiation audit (m6)",
  statement="audit_cycle_bound.py: 32 delta-bit eta identities, wrap geometry on 4,950 3-cycles m<=300, W positivity on 150,480 cases, closure at q_min for 132,000+ classifier shapes, 435,371 stabilized DP rows valid. Coordinator reran run_all.sh exit 0.",
  depends_on=["lem_m8_order3_coset_covering"], refs=[], lean=".ultramath/smxym6ggh/m6/audit_cycle_bound.py"),
 dict(id="check_m6_kdc_audit", kind="example", status="checked",
  name="KDC/Kneser filter soundness audit and Delta=41 scan baseline (m6)",
  statement="audit_kdc.py: 6,938 actual q=9 Kunz vectors m<=6, zero false kills, zero size mismatches; brute-force sumset/stabilizer check on all 790 actual vectors m=4,5 passes; scan_pq1_hits(9,41) reproduced 11,014 partitions / 13,572 hits. Coordinator reran run_all.sh exit 0.",
  depends_on=["lem_m1_level_closure_necessity"], refs=[], lean=".ultramath/smxym6ggh/m6/audit_kdc.py"),
 # ---------------- m3: uniform analytic + layers t=30..34 ----------------
 dict(id="thm_m3_uniform_order3_cycle_bound", kind="theorem", status="proved",
  name="Uniform order-3 cycle bound D<=2m/3-1 for all t>=0 (m3)",
  statement="Let m=3u>=3, u=m/3, v=2u, deficits d_u=q-A_u, d_v=q-A_v with A_u,A_v>=1 and all other deficits <=M, 2M<q-1. Then D<=2m/3-1. Proof: source dichotomy forces every decomposition to use u or v; target u only as v+v and v only as u+u; on each 3-cycle C_x, all 32 delta-bit eta sums give all-u 3A_u<=2 impossible, all-v 3A_v<=1 impossible, mixed 2-cycle A_u+A_v<=1 impossible; both u,v decomposing also forces A_u+A_v<=1. Verified by verify_cycle_lemma.py (exit 0): 32 patterns, 4,950 cycles m<=300, 131,947 classifier shapes, 584,726 saved DP rows consistent, 282,150 W-margin cases. Corollary kills stabilised k=2 dominance-failing branch for all t.",
  depends_on=["def_W0","def_apery","thm_m7_sparse_q41_L_3q26"], refs=[], lean=".ultramath/smxym6ggh/m3/verify_cycle_lemma.py"),
 dict(id="thm_m3_large_q_sparse_uniform", kind="theorem", status="proved",
  name="Uniform large-q sparse theorem q>=Q(t) and |L|=3q+t => W>=0 (m3)",
  statement="For every t>=0 define K(t)=floor(2(t+5)/5)+2 and Q(t)=max(41,4t+2,t+6K(t)). Every numerical semigroup with q>=Q(t) and |L|=3q+t satisfies W=e|L|-c>=0. Proof by the complete branch decomposition: k=0, k=1 dominance holding/failing (D<=7 when q>=4t+2), k=2 dominance holding (closure contradiction or |T|<=3 and W>=m(q+t)/2-3(3q+t)>=q+7t), k=2 dominance failing (A1>=K => Pany<=13 => W>=q+7t; A1<K => closure holds and cycle bound gives W>=mt/3+3q+t+rho), k>=3 branches thresholds <Q, k>=6 impossible. Verified by verify_large_q_uniform.py exit 0 (all integer thresholds/margins). Q(27..35)=111,118,119,126,127,130,135,138,143.",
  depends_on=["thm_m3_uniform_order3_cycle_bound"], refs=[], lean=".ultramath/smxym6ggh/m3/verify_large_q_uniform.py"),
 dict(id="thm_m3_k2dh_kill", kind="theorem", status="proved",
  name="Complete k=2 dominance-holding kill for q>=3t+2 and exact scans t=27..34 (m3)",
  statement="For q>=3t+2 every k=2 dominance-holding shape is impossible or has W>=0: closure contradicts A2>=2A1+3 via self-pair; closure failure forces 3A2>=q-t+2>=2t+4>2t+3 hence |T|<=3, D<=m/2+3, W>=q+7t>0. For q=41..3t+1 exact scans k2dh_scan.py check margin-unresolved partitions 1,455/4,544/9,971/19,049/33,498/55,973/89,844/140,109 for t=27..34 with zero survivors; independent scan_k2dh.py checks 13,634/18,234/24,206/31,938/41,879 |T|>=4 partitions all closure-holding.",
  depends_on=["thm_m3_large_q_sparse_uniform"], refs=[], lean=".ultramath/smxym6ggh/m3/k2dh_scan.py"),
 dict(id="thm_m3_sparse_q41_L_3q34", kind="theorem", status="proved",
  name="Sparse Wilf theorem |L|<=3q+34 for q>=41; first open layer t=35 (m3 + m8)",
  statement="Every numerical semigroup S with q(S)>=41 and |L(S)|<=3q+34 satisfies W=e|L|-c>=0; equivalently every counterexample with q>=41 has |L|>=3q+35. Combines t=27..29 (thm_m8_sparse_q41_L_3q29; also independently m7 DP) and t=30..34 from m3 layer verifiers. For t=30..34: exact k2df scans checked 1,106,199/1,911,030/3,054,362/4,219,099/5,164,790 closure-failing shapes with 0 survivors and min B4 710/720/730/584/593; k2dh zero survivors; small-q survivors 129/295/623/1,217/2,246 settled (K3 closure, DH B_match/parity, K5 five-subset, 1,810 jobs, 39,936 saved Kunz CNFs all UNSAT, 0 SAT); A1=1 branch 10,921/15,238/21,037/28,763/38,980 cases settled. Coordinator reran analytic verifiers and k2dh_scan; independently re-ran compute_all/classification and manifest coverage for t=30..34, sampled 40 CNFs per layer rebuilt/text/SHA-matched UNSAT under cadical195 and kissat404; t=30 full verify_t30.py rerun exit 0. First open layer t=35, analytic tail q>=Q(35)=143; open band q=41..142.",
  depends_on=["thm_m8_sparse_q41_L_3q29","thm_m3_large_q_sparse_uniform","thm_m3_k2dh_kill","thm_m3_uniform_order3_cycle_bound"], refs=[], lean=".ultramath/smxym6ggh/m3/verify_t34.py"),
 dict(id="check_m3_layers_t30_t34_verify", kind="example", status="checked",
  name="Exact verification of sparse layers t=30..34 (m3)",
  statement="Coordinator reran verify_large_q_uniform.py, verify_cycle_lemma.py, verify_barriers.py, k2dh_scan.py 27..34 (all exit 0); ran a coordinator verifier recomputing compute_all for t=31..34 (job/classification counts matched), validating all 39,936 manifest records' coverage of 1,810 jobs x (m-1) rho values and exact K, and rebuilding/checking 40 sampled CNFs per layer x t30..34 UNSAT under cadical195 and kissat404; t=30 full verify_t30.py also rerun; SHA256SUMS 27/27 OK. Saved layer logs verify_t30.out/verify_t31..34_fast.out all pass (total 4,510 survivors, 39,936 certificates, 0 SAT). Barrier certificate t=104,q=42,A=(2,20) verified.",
  depends_on=["thm_m3_sparse_q41_L_3q34"], refs=[], lean=".ultramath/smxym6ggh/m3/verify_t34.py"),

 # ---------------- m7: independent DP/transient sparse verification ----------------
 dict(id="thm_m7_sparse_q41_L_3q30", kind="theorem", status="proved",
  name="Sparse Wilf theorem |L|<=3q+30 for q>=41 via DP/transient scan (m7)",
  statement="Every numerical semigroup S with q(S)>=41 and |L(S)|<=3q+30 satisfies W=e|L|-c>=0; equivalently every counterexample with q>=41 has |L|>=3q+31. Second independent proof of t=27..30 (extends thm_m7_sparse_q41_L_3q26): small-q exact branch enumeration with all survivors killed (SAT/flow/closure/five-subset lemma), k=2 dominance-failing eventual classifier 33307/43124/55516/71139 survivors, transient exact scans q=41..q_stab-1 over 16,051,047 rows, order-3 cycle DP over 414,772 stabilized 3|m rows all maxD<=2m/3 (worst gap -1), 207 (shape,m) cases / 4,377 saved Kunz CNF UNSAT certificates with zero SAT. Verifier verify.py exit 0 (coordinator fast rerun exit 0). A1=1 k=3 repair t=18..30 included. Current combined sparse frontier superseded to t=35 by thm_m3_sparse_q41_L_3q34.",
  depends_on=["thm_m7_sparse_q41_L_3q26","lem_m8_a1_k3_repair"], refs=[], lean=".ultramath/smxym6ggh/m7/verify.py"),
 dict(id="check_m7_verify_t27_t30", kind="example", status="checked",
  name="Independent verification of m7 sparse t=27..30 DP package",
  statement="Coordinator reran verify.py --skip-scan-rerun --skip-classify-rerun --skip-smallq-rerun: exit 0 (476.6s), output matches saved verify.out except skipped classifier line and timings. Re-solved all 4,377 saved CNF certificates UNSAT with cadical195, tar SHA verified; SAT encoder brute validation 280 cases; k=2 dominance-holding shapes 6932/9617/13209/17998 and DP jobs 525/859/1388/2170 checked; smallq survivors 6/18/54/129 killed; transient scans 2,349,890/3,344,594/4,320,841/6,035,722 rows; DP rows 65,067/86,475/113,875/149,355 all maxD<=2m/3; order3_dp reproduces 300 prior t=26 rows exactly; C++ sources identical to prior accepted m7 for 3/3 files. SHA256SUMS 98/98 OK.",
  depends_on=["thm_m7_sparse_q41_L_3q30"], refs=[], lean=".ultramath/smxym6ggh/m7/verify.py"),

 # ---------------- m2: q=9 p_q=1 Delta=41,42 closed ----------------
 dict(id="lem_m2_kdc_closure_q9", kind="lemma", status="proved",
  name="Kneser divisor closure criterion (KDC) for q=9 p_q=1 (m2)",
  statement="Let l_0=0, l_r=q-d_r levels, L_a={r in Z/m: l_r<=a}, S[a]=|L_a|=1+sum_{j<=a} mult(q-j). Global closure gives L_{a1}+...+L_{ak} subseteq L_r for r=sum a_t+k-1<=8. Since r*=m-1-rho has level q>r, r* notin L_r, so the stabilizer H of the sumset has order d|m with d<m and (m/d) not dividing r*, and Kneser gives S[r] >= d(sum ceil(S[a_t]/d)-(k-1)). If no admissible divisor d satisfies this for any tuple with r<=8, the hit is non-realisable for all rho in its range. Implementation kdc.py checks all 21 nondecreasing tuples; validated on all 6,938 valid q=9 level vectors m=4,5,6 (2,911 p_q=1) with zero false kills; kills 44,810/66,672 calls in Delta=41/42 and 96,519 pre-SAT at Delta=43.",
  depends_on=["thm_m2_q9_pq1_L_ge_52"], refs=[], lean=".ultramath/smxym6ggh/m2/kdc.py"),
 dict(id="lem_m2_region_allocation_bound_q9", kind="lemma", status="proved",
  name="Target-region and allocation-additive pair bounds for q=9 p_q=1 (m2)",
  statement="For allocation h_u=|R_u cap H| (u=2..9, h_1=0), l_u=n_u-h_u, l_9>=1, the exact region/carry geometry of potential level-9 pairs gives upper bounds P_L,P_H on potential pairs targeting L=[1,r*] and H=[r*+1,m-1] (LL/LH/HH classes with kappa 0,1,-1). With p_q=1, decomposable level-9 targets are l_9-1 in L and h_9 in H (or l_9 and h_9-1), so realisability requires (l_9-1<=P_L and h_9<=P_H) or (h_9>=1, l_9<=P_L and h_9-1<=P_H); also the capped pair bound Pcap(h)>=alpha_q. If no admissible allocation satisfies both, the call is impossible (status A): kills 3,482/5,516 calls in Delta=41/42 (8,016 at Delta=43). Exact geometry validated for 3<=m<=24 (caps), 3<=m<=18 (target region), 3<=m<=40 (kappa), all actual p_q=1 vectors m<=6.",
  depends_on=["thm_m2_q9_pq1_L_ge_52"], refs=[], lean=".ultramath/smxym6ggh/m2/regionbound.py"),
 dict(id="lem_m2_alloc_refined_cnf", kind="lemma", status="proved",
  name="Single-selector allocation-refined carry-form CNF equisatisfiability (m2)",
  statement="For a call surviving B,K,A, let mathcal H be the nonempty set of allocations satisfying the region/allocation necessary conditions. Take the exact base carry-form CNF (sat_exist or slackk), add selector s_h for each h in H, gate exact H-level counts s_h => #{r in H: l_r=u}=h_u (u=2..9), and add OR_h s_h. Any realising semigroup has an allocation in H and satisfies its gate; conversely a model selects some h and satisfies exact H counts, hence is equisatisfiable with the exact CNF restricted to surviving allocations. Cut hard-tail CPU 2.5-3.5x; all UNSAT certificates sampled with plain exact CNF+kissat404; 30 positive controls accepted.",
  depends_on=["lem_m2_region_allocation_bound_q9","lem_m2_kdc_closure_q9"], refs=[], lean=".ultramath/smxym6ggh/m2/sat_alloc.py"),
 dict(id="thm_m2_q9_pq1_L_ge_52", kind="theorem", status="proved",
  name="q=9 p_q=1 frontier |L|>=52 (Delta>=43) (swarm smxym6ggh, m2)",
  statement="Every minimal-depth p_q=1 counterexample to Wilf's conjecture with q=9 has |L|>=52 (equiv. Delta=|L|-q>=43). Extends report 4 (Delta<=40) by complete layers Delta=41 and 42. Exact canonical counts (priority B<K<A<U, S=0): Delta=41: 11,014 partitions, 13,572 hits, 286,875 calls = B 172,686, K 44,810, A 3,482, U 65,897; Delta=42: 12,446 partitions, 17,779 hits, 428,410 calls = B 254,956, K 66,672, A 5,516, U 101,266. Totals closed: 23,460 partitions, 31,351 hits, 715,285 calls, 548,122 pre-SAT kills (76.6%), 167,163 UNSAT, 0 SAT. Verifiers verify_delta41.py and verify_delta42.py exit 0 (coordinator reran run_all.sh; coordinate full SHA manifest 120/120). First open layer Delta=43 (|L|=52), exact pre-SAT counts recorded (14,008 partitions, 26,460 hits, 625,495 calls; residual 152,280 SAT calls not swept).",
  depends_on=["thm_m2_q9_pq1_L_ge_48","lem_m2_kdc_closure_q9","lem_m2_region_allocation_bound_q9","lem_m2_alloc_refined_cnf","def_apery","def_depth"], refs=[], lean=".ultramath/smxym6ggh/m2/verify_delta42.py"),
 dict(id="check_m2_q9_delta41_42_sat", kind="example", status="checked",
  name="Exact verification of q=9 p_q=1 layers Delta=41 and 42 (m2)",
  statement="Coordinator ran run_all.sh: verify_delta41.py exit 0 (53.7s) and verify_delta42.py exit 0; checks formal scan totals, all 13,572+17,779 certificate records complete/unique, every B/K/A/U status re-derived exactly from pair bound/KDC/allocation existence, zero SAT/witnesses, filter geometry validations, 6,938 actual q=9 level vectors m<=6 (2,911 p_q=1), 30 single-selector positive controls, 40/20 stratified U calls re-solved UNSAT with unstrengthened plain exact CNF+kissat404, provenance and prior-cert SHA; SHA256SUMS 120/120 OK. Delta=43 exact pre-SAT summary saved (residual 152,280 calls, open).",
  depends_on=["thm_m2_q9_pq1_L_ge_52"], refs=[], lean=".ultramath/smxym6ggh/m2/run_all.sh"),
 dict(id="ex_m2_delta43_presat_barrier", kind="example", status="checked",
  name="Delta=43 exact presat barrier and first open q=9 p_q=1 layer (m2)",
  statement="Exact scan and pre-SAT classification at Delta=43 (|L|=52): 14,008 partitions, 26,460 hits, 625,495 calls = B 368,680, K 96,519, A 8,016, residual 152,280 calls not SAT-swept (30-call sample mean 0.331 CPU-s/call, extrapolated ~14 CPU-hours). No Delta=43 obstruction is claimed; first open q=9 p_q=1 layer is Delta=43.",
  depends_on=["thm_m2_q9_pq1_L_ge_52"], refs=[], lean=".ultramath/smxym6ggh/m2/certs/delta43_presat_summary.json"),
]

def main():
    with open(LOCK, "w") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        data = json.loads(JSON.read_text())
        nodes = data["nodes"]
        ids = {n.get("id") for n in nodes} | {n["id"] for n in NODES}
        changed = []
        for raw in NODES:
            n = dict(raw)
            deps = [x for x in n.get("depends_on", []) if x in ids]
            n["depends_on"] = deps
            found = False
            for i, old in enumerate(nodes):
                if old.get("id") == n["id"]:
                    nodes[i] = n; found = True; break
            if not found:
                nodes.append(n); ids.add(n["id"])
            else:
                ids.add(n["id"])
            changed.append(n["id"])
        fd, tmp = tempfile.mkstemp(dir=str(AP), suffix=".tmp")
        with os.fdopen(fd, "w") as f:
            json.dump(data, f, ensure_ascii=False, indent=1); f.write("\n")
        os.replace(tmp, JSON)
        print("updated/added", len(changed), "total nodes", len(nodes))
        fcntl.flock(lf, fcntl.LOCK_UN)

if __name__ == "__main__":
    main()
