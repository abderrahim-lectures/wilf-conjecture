#!/usr/bin/env python3
"""Append counterexample-construction-7 nodes to axiom-path under flock (idempotent)."""
import fcntl, json, os, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
AP = ROOT / "axiom-path"; JSON = AP / "axiom-path.json"; LOCK = AP / ".axiom-path.lock"
BASE = ROOT / "research" / "counterexample-construction-7"

def summ(delta):
    p = BASE / "certs" / f"delta{delta}_summary.json"
    if p.exists():
        d = json.load(open(p))
        return ('B=%d K=%d A=%d C=%d R=%d U=%d E=%d S=%d' %
                tuple(d[c] for c in ('B','K','A','C','R','U','E','S')))
    return "counts in certs/delta%d_summary.json" % delta

D43 = summ(43); D44 = summ(44)

NODES = [
 dict(id="lem_m1_reflection_fixed_point_correction", kind="lemma", status="proved",
  name="Reflection-duality fixed-point correction and CC6 add_reflection erratum (m1)",
  statement=("For r'=(r*-r) mod m, reflection duality gives l_r+l_{r'}>=q if r,r'<=r* and >=q+1 otherwise. "
             "When r=r' this is the single-variable bound 2*l_r>=need, so the exact clause forbids level u only if 2u<need. "
             "CC6 sweep43.py/sweep44.py add_reflection instead added [-X(r,u)] whenever u+v<need for some v in dom[r]; "
             "since min(dom[r])<u this overconstrains by extra unit clauses (levels u with 2u>=need but u+min_dom<need). "
             "m1 verified an actual q=9,p_q=1,Delta=41 semigroup rejected by the buggy clauses but satisfying the true reflection bound and all base Kunz/primitive constraints, "
             "and counted 361/600 stratified sample calls affected (117/200 D43 fast, 136/200 D43 PT, 108/200 D44 PT). "
             "Exact structural classification over all survivor calls: Delta=43 affected 32,400/46,898; Delta=44 affected 51,147/74,027. "
             "The corrected clause set (fixed point unit only when 2u<need) accepts all 9 saved actual Delta=41 semigroups."),
  depends_on=[], refs=[], lean=".ultramath/smxzjopzd/m1/scripts/check_reflection_bug.py"),
 dict(id="check_cc7_m1_lrat_proof_layer", kind="example", status="checked",
  name="600-call base-only LRAT proof layer and PT/gate unit tests (m1)",
  statement=("600 deterministic stratified calls (200 D43 fast, 200 D43 PT, 200 D44 PT) each have a base-only exact carry-form CNF "
             "(no reflection clauses, no allocation gates) solved with cadical195 and an LRAT proof independently verified UNSAT by a C++ and a Python checker: "
             "600/600 VERIFIED_UNSAT, 4,598,995 RUP additions, 0 RAT, raw proof bytes 1,004,564,584 (gzip 299,118,307), manifest SHA-256 14430614c2b55993e91365e9aea26aec48ae2d7a67256c3b40e6bb906d355643. "
             "Unit tests: unary-counter equivalence 258 assignments/2,374 thresholds; shared-gate assembly 96 cases/3,912 assignments/7,824 solver calls; "
             "PT-vs-plain equivalence 1,765 configurations; 9/9 actual q=9,p_q=1 positive controls accepted."),
  depends_on=["lem_m1_reflection_fixed_point_correction","lem_m4_exact_cnf_engine_v2"], refs=[],
  lean=".ultramath/smxzjopzd/m1/certs/summary.json"),
 dict(id="lem_m3_t36_core_lean", kind="lemma", status="proved",
  name="Lean 4 T36Audit: sparse t=36 core arithmetic and branch bounds (m3)",
  statement=("T36Audit.lean contains 43 checked declarations for sparse t=36: K(36)=18, Q(36)=146, branch range bounds "
             "(k3dh/k4dh q<=145, k4df q<=77, k3df q<=83, k5 q<=77, k6 impossible q>=41), margin inequalities k0, k1 dh/df, k2 dh T3, "
             "k2 df A1>=18, k4 df Pany<=10, cycle W margin, L1/L2/L3 arithmetic margins, k3dh T0 margin, k5 margin, and finite-descent/coset-counting cores. "
             "CheckT36.lean reports only propext, Classical.choice, Quot.sound for every declaration (nine decide constants no axioms; no native_decide/sorry)."),
  depends_on=["thm_m3_large_q_sparse_uniform"], refs=[], lean=".ultramath/smxzjopzd/m3/T36Audit.lean"),
 dict(id="thm_cc7_sparse_q41_L_3q36", kind="theorem", status="proved",
  name="Sparse Wilf theorem |L|<=3q+36 for q>=41; first open layer t=37 (CC7 m5/m7/m3/coordinator)",
  statement=("Every numerical semigroup S with q(S)>=41 and |L(S)|<=3q+36 satisfies W=e|L|-c>=0; equivalently every counterexample with q>=41 has |L|>=3q+37. "
             "First open sparse layer t=37: Q(37)=150, open band q=41..149. Tail q>=146 is prior Theorem 2.5 (K(36)=18). "
             "Band q=41..145 closed with ZERO SAT jobs: k2dh 99,168 at-least-4 partitions (m8 exact-4 70,832) all closure-holding; "
             "k2df 22,989,154 B4-checked min margin 611, 0 survivors; k3df A1>=2 2,546,412,700 shapes, tight scan 64,474,830 = Pany<=13 2,481,937,870 + L1 7,009,301 + B4 57,465,529, 2,710 SURV rows all closure+C1; "
             "k3df A1=1 69,897 = B4 67,147 + 2,750 all closure+C1, 626 job entries/502 shapes; k3dh 8,522,693 = B4 8,521,113 + L2 1,580, Trest=0 analytic; "
             "k4df 30,347,317 all B4, q>=78 analytic Pany<=10; k4dh 1,233,538 = B4 1,231,610 + L3 1,928; "
             "k5 40,047 = B4 40,042 + five-subset 4 + B_match/B5 1. All 6,223 survivor rows and 626 A1 entries killed by L1/L2/L3 or five-subset/B_match; residual SAT jobs 0. "
             "Corrections: k5 has 5 rows; K3 has 2,710 rows; k2dh at-least-4 vs exact-4 gap filled (also t=35 counts 54,613 vs 75,773 unaffected); job workload 68,260 not 54,391."),
  depends_on=["lem_m5_t35_L1_L2_L3","thm_m3_large_q_sparse_uniform","lem_m3_t36_core_lean"], refs=[],
  lean="research/counterexample-construction-7/scripts/verify_t36_dispatch.py"),
 dict(id="check_cc7_t36_branch_scans", kind="example", status="checked",
  name="Independent t=36 branch scan/DP verifications and zero-residual dispatch (m5/m7/m3/coordinator)",
  statement=("m5 recompiled and re-ran all six exact C++ branch scans byte-identically (k2df, k3df tight, k3dh, k4df, k4dh, k5), DP-recomputed aggregate counts, "
             "filled the k2dh at-least-4 partition gap (99,168 all closure-holding), checked every SURV row field and L1/L2/L3 hypothesis, and re-ran the uniform tail verifier; "
             "m7 independently verified closure with its own exact verifier and q=41 k3 slice; m3 independently recomputed light enumerations and log summaries; "
             "coordinator verify_t36_dispatch.py passed 1,309,388 exact checks including 12 SHA-256 hashes, admissibility 41,722 triples, five-subset 15,504 subsets, all branch counts/rows, analytic thresholds and uniform tail. "
             "All three member run_all scripts and the coordinator dispatch verifier exit 0."),
  depends_on=["thm_cc7_sparse_q41_L_3q36"], refs=[],
  lean=".ultramath/smxzjopzd/m5/verify_t36.py"),
 dict(id="check_cc7_m4_foundational_audit", kind="example", status="checked",
  name="Exhaustive Kunz/Apery model, filter soundness and sharpness audit (m4)",
  statement=("Exhaustive enumeration of 23,539,522 valid Kunz vectors x in [1,9]^{m-1}, 4<=m<=10 (all semigroups multiplicity<=10 depth<=9) checks Kunz inequalities, monoid closure, conductor, ell, primitive set, W, W=mDelta+rho-D(q+Delta), W0 and reflection duality (183,850,440 reflection pair checks): 0 failures. "
             "All 4,160,327 actual q=9,p_q=1 semigroups m<=10 pass capacity+reflection+KDC with 0 false kills; all 21,369 profiles satisfy D<=B4 and D<=B_match; closure-ok 12,638 vectors satisfy D<=2m/3-1; parity hypotheses 178,441 with 0 false kills. "
             "Boundary audit re-derives all 1,405,327 saved Delta=43/44 survivor allocations, all 1,166 PR kill rows and 350 P sample rows with zero mismatches; 87 actual semigroup witnesses and 56 B4/Bmatch tight examples independently verified; 2,013 geometry cap configurations checked. "
             "Coordinator re-ran run_all.sh exit 0, SHA256SUMS OK and verify_witnesses.py exit 0."),
  depends_on=[], refs=[], lean=".ultramath/smxzjopzd/m4/run_all.sh"),
 dict(id="check_cc7_m8_symmetry_rigidity", kind="example", status="checked",
  name="Symmetry rigidity, profile monotonicity and allocation orbit census (m8)",
  statement=("Admissible deficit relation has trivial value-permutation automorphism group for q=9 (all 40,320 permutations checked) and q=41..56 (distinct exact signatures); "
             "carry-form Kunz residue automorphism group trivial on all 1,223 relevant (m,rho): 30,105 non-trivial units and 1,223 reflections fail eps/kappa preservation with explicit witnesses; "
             "all 46,898 / 74,027 survivor calls and 2,381 t=36 jobs distinct modulo tested symmetries; rho involutions and 53 affine/reversal maps explicitly non-symmetric except an accidental 40-profile D43<->D44 unit-5/unit-2 census bijection; "
             "profile-fiber monotonicity P<PR<R on 18,962+30,928 groups; allocation orbit census 1,343,724 distinct orbit keys checked by exact C++ (0 failures); actual semigroup rigidity m=4,5,6."),
  depends_on=[], refs=[], lean=".ultramath/smxzjopzd/m8/verify_symmetry.py"),
 dict(id="check_cc7_m2_frontier_ledger", kind="example", status="checked",
  name="Exact frontier coverage ledger (m2)",
  statement=("Exact threshold algebra K(t),Q(t) for t=0..600 (Q(36)=146, max_{t<=36} Q(t)=146); Delta=41..44 bookkeeping identities; exact sweep set partition tracking; "
             "t=36 branch coverage and complete job accounting (2,381 shape-jobs = 3,051 (shape,m) pairs = 68,260 rho calls; A1=1 626 entries; k5 5 survivors all closed); "
             "frontier cell partition q=41..400 (first open 3q+36 for q=41..52, 3q+37 for q>=53) and q=9 Delta<=42 certified closed; 81 artifact SHA-256 anchors. "
             "Coordinator re-ran run_all.sh exit 0 (353,973 exact checks)."),
  depends_on=["thm_cc7_sparse_q41_L_3q36","thm_cc7_delta43_closed","thm_cc7_delta44_closed"], refs=[],
  lean=".ultramath/smxzjopzd/m2/scripts/frontier_verify.py"),
 dict(id="thm_cc7_delta43_closed", kind="theorem", status="proved",
  name="q=9 p_q=1 layer Delta=43 closed under corrected reflection clauses (CC7)",
  statement=("Every minimal-depth p_q=1 counterexample to Wilf's conjecture with q=9 has |L|>=53 (Delta>=44). "
             "Delta=43 full certificate: 14,008 partitions, 26,460 hits, 625,495 calls, " + D43 + ", zero SAT models. "
             "46,898 filter survivors: 32,400 reflection-bug affected calls plus remaining unsolved calls re-solved with corrected fixed-point reflection clauses, shared allocation gates and PT carry-form CNF (glucose42); "
             "13,058 unaffected old records retained (buggy and corrected clause sets coincide); all survivor calls U/E with zero SAT."),
  depends_on=["thm_m2_q9_pq1_L_ge_52","lem_m1_primcap_reflection_filter_q9","lem_m4_exact_cnf_engine_v2",
              "lem_m1_reflection_fixed_point_correction","check_cc7_delta43_certificate"], refs=[],
  lean="research/counterexample-construction-7/scripts/verify_delta.py"),
 dict(id="check_cc7_delta43_certificate", kind="example", status="checked",
  name="Delta=43 full certificate, corrected sweep and independent filter rebuild (CC7)",
  statement=("Census 14,008/26,460/625,495; filter C++ rebuild over all 152,280 residual rows gives 105,382 kills (104,927 P + 455 PR) and 46,898 survivors with exact allocation lists; "
             "corrected sweep records complete (affected 32,400; valid old 13,058; corrected+new calls cover all remaining calls), zero SAT; "
             "canonical full_delta43.jsonl carries complete status strings matching re-derived B/K/A and C/R/U/E; stratified sample re-solved UNSAT with plain exact CNF + kissat404; "
             "9 actual Delta=41 semigroups satisfy corrected reflection clauses; SHA inventory saved."),
  depends_on=["lem_m1_reflection_fixed_point_correction","lem_m1_primcap_reflection_filter_q9","lem_m4_exact_cnf_engine_v2"], refs=[],
  lean="research/counterexample-construction-7/scripts/verify_delta.py"),
 dict(id="thm_cc7_delta44_closed", kind="theorem", status="proved",
  name="q=9 p_q=1 layer Delta=44 closed under corrected reflection clauses (CC7)",
  statement=("Every minimal-depth p_q=1 counterexample to Wilf's conjecture with q=9 has |L|>=54 (Delta>=45). "
             "Delta=44 full certificate: 15,761 partitions, 33,947 hits, 901,722 calls, " + D44 + ", zero SAT models. "
             "74,027 filter survivors: 51,147 reflection-bug affected calls plus remaining unsolved calls re-solved with corrected reflection clauses, shared allocation gates and PT carry-form CNF; "
             "6,807 unaffected old records retained; all survivor calls U/E with zero SAT."),
  depends_on=["thm_cc7_delta43_closed","lem_m1_primcap_reflection_filter_q9","lem_m4_exact_cnf_engine_v2",
              "lem_m1_reflection_fixed_point_correction","check_cc7_delta44_certificate"], refs=[],
  lean="research/counterexample-construction-7/scripts/verify_delta.py"),
 dict(id="check_cc7_delta44_certificate", kind="example", status="checked",
  name="Delta=44 full certificate, corrected sweep and independent filter rebuild (CC7)",
  statement=("Census 15,761/33,947/901,722; filter C++ rebuild over all 223,530 residual rows gives 149,503 kills (148,792 P + 711 PR) and 74,027 survivors with exact allocation lists; "
             "corrected sweep records complete (affected 51,147; valid old 6,807), zero SAT; canonical full_delta44.jsonl complete status strings verified against pre-SAT B/K/A and C/R/U/E; "
             "stratified sample re-solved UNSAT with plain exact CNF + kissat404; SHA inventory saved."),
  depends_on=["lem_m1_reflection_fixed_point_correction","lem_m1_primcap_reflection_filter_q9","lem_m4_exact_cnf_engine_v2"], refs=[],
  lean="research/counterexample-construction-7/scripts/verify_delta.py"),
]

def main():
    with open(LOCK, "w") as lf:
        fcntl.flock(lf, fcntl.LOCK_EX)
        data = json.loads(JSON.read_text()); nodes = data["nodes"]
        ids = {n.get("id") for n in nodes} | {n["id"] for n in NODES}
        for raw in NODES:
            n = dict(raw)
            n["depends_on"] = [x for x in n.get("depends_on", []) if x in ids]
            found = False
            for i, old in enumerate(nodes):
                if old.get("id") == n["id"]:
                    nodes[i] = n; found = True; break
            if not found:
                nodes.append(n)
            ids.add(n["id"])
        fd, tmp = tempfile.mkstemp(dir=str(AP), suffix=".tmp")
        with os.fdopen(fd, "w") as f:
            json.dump(data, f, ensure_ascii=False, indent=1); f.write("\n")
        os.replace(tmp, JSON)
        print("updated/added", len(NODES), "total nodes", len(nodes))
        fcntl.flock(lf, fcntl.LOCK_UN)

if __name__ == "__main__":
    main()
