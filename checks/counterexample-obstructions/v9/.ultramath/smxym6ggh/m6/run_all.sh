#!/usr/bin/env bash
# Single re-runnable audit command for member m6 (swarm smxym6ggh).
# Exact Python integers/Fraction, exact CNF SAT (cadical195), Lean 4.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
export LEAN_PATH="$HERE:$REPO/lean/.lake/build/lib/lean:${LEAN_PATH:-}"
cd "$HERE"

echo "== [1] t=27 survivor audit =="
python3 audit_t27_shapes.py > audit_t27_shapes.out
tail -1 audit_t27_shapes.out

echo "== [2] A1=1 k=3 branch audit / prior m7 gap repair =="
python3 audit_a1_k3.py > audit_a1_k3.out
tail -1 audit_a1_k3.out

echo "== [3] analytic branch inequalities =="
python3 audit_analytic.py > audit_analytic.out
tail -1 audit_analytic.out

echo "== [4] Lean 4 formalization =="
lean -o SparseAudit.olean SparseAudit.lean
lean -o FiveSubset.olean FiveSubset.lean
lean CheckSparse.lean | tee check_sparse_axioms.out

echo "== [5] Exact Kunz SAT validation and t=28/29 survivor audit =="
python3 validate_kunz_sat.py > validate_kunz_sat.out
tail -1 validate_kunz_sat.out
python3 audit_t28_29_sat.py > audit_t28_29_sat.out
tail -1 audit_t28_29_sat.out

echo "== [6] Uniform cycle bound audit =="
python3 audit_cycle_bound.py > audit_cycle_bound.out
tail -1 audit_cycle_bound.out

echo "== [7] d2/m7 classifier, dp_input, DH jobs, dp_t27 and scan t27 =="
env -u AUDIT_SCAN python3 audit_d2.py ../m7 27 28 29 > audit_d2_ce_dh.out
cat audit_d2_ce_dh.out
AUDIT_SCAN=1 python3 audit_d2.py ../m7 27 > audit_d2_t27_full.out
cat audit_d2_t27_full.out

echo "== [8] q=9 KDC filter audit and Delta=41 scan baseline =="
python3 audit_kdc.py > audit_kdc.out
tail -1 audit_kdc.out

echo "== [9] d8/m5 live settlement verifier re-run =="
python3 "$REPO/.ultramath/smxym6ggh/m5/scripts/verify_live_settle.py" | tee audit_m5_live_settle.out

echo "ALL M6 AUDIT CHECKS COMPLETED"
