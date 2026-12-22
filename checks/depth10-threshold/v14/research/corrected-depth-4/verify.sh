#!/usr/bin/env bash
# Single coordinator reproduction command for research/corrected-depth-4.
# Re-runs every accepted exact verifier (about 25--35 min on the shared VM).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"
echo "=== m5 boolean large-n/interval && q=17..200 ==="
bash "$HERE/audit_m5_boolean/run.sh"
echo "=== m3 boolean analytic + exact table q=17..200 ==="
( cd "$HERE/audit_m3_boolean" && python3 verify.py )
echo "=== m7 Lean boolean archive ==="
( cd "$HERE/audit_m7_lean_boolean" && bash run_all.sh )
echo "=== m6 cap chain, cap table q=17..200, margin propagation ==="
( cd "$HERE/audit_m6_chain_margin" && bash run.sh )
echo "=== m8 support-{1,2} q=8/q=9 + Farey 35/148 (fast CAD replay) ==="
( cd "$HERE/audit_m8_support_farey" && bash scripts/verify.sh fast )
python3 "$HERE/verify_erratum_m8.py"
echo "=== m1 completion layers (fast scan + deterministic CNF sample) ==="
( cd "$HERE/audit_m1_completion" && bash run.sh )
echo "=== m2 depths 23,24,25 exact dual certificates ==="
( cd "$HERE/audit_m2_depth23_25" && bash run_all.sh )
echo "ALL CORRECTED-DEPTH-4 CHECKS PASSED"
