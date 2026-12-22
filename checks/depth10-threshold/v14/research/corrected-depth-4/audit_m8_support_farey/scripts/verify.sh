#!/usr/bin/env bash
# Single reproduction command for member m8 (swarm smxyigmus, direction d1).
# Usage: bash scripts/verify.sh [full|fast]
#   full (default): also re-runs the three q=8 alpha<=1/3 CAD computations
#                   (~10 min under load); fast uses the saved exact JSON
#                   certificates for those (already logged).
# The even longer full-alpha CAD re-runs are in verify_full_cad.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
MODE="${1:-full}"
echo "=== 1. Reproduce 148 open profiles and exact H(q,n) ==="
python3 scripts/verify_148_repro.py
echo "=== 2. Exact q=8 n=3 LP dual certificates ==="
python3 scripts/verify_lp_q8.py
python3 scripts/verify_lp_q9.py
python3 scripts/check_q9_partial.py
echo "=== 3. Exact q=8 n=3 finite enumeration (m<=120) ==="
g++ -O3 -std=c++17 -o work/finite_support_coprime scripts/finite_support_coprime.cpp
./work/finite_support_coprime 8 120 > logs/finite_q8_n3_M120_verify.log
python3 scripts/check_finite_log.py logs/finite_q8_n3_M120_verify.log
echo "=== 4. From-definitions witnesses and Family B equalities ==="
python3 scripts/witness_check_q8.py
echo "=== 5. Exact cell-wise dual certificates (14 profiles, 780 cells) ==="
python3 scripts/verify_cellwise_extra.py
echo "=== 6. q=8 n=3 CAD query bounds (alpha <= 1/3) ==="
if [ "$MODE" = "full" ]; then
  python3 scripts/run_cad_q8.py 0 > logs/verify_cad_q8_p0.log 2>&1 &
  P0=$!
  python3 scripts/run_cad_q8.py 1 > logs/verify_cad_q8_p1.log 2>&1 &
  P1=$!
  python3 scripts/run_cad_q8.py 2 > logs/verify_cad_q8_p2.log 2>&1 &
  P2=$!
  wait $P0 $P1 $P2
  echo "CAD q=8 alpha<=1/3 rerun complete"
else
  echo "FAST mode: using saved work/cad_q8_p*.json from the logged exact runs"
fi
python3 scripts/assembly_check_q8.py
echo "=== 7. Full-alpha CAD records and 148-profile accounting ==="
python3 scripts/verify_full_cad_records.py
echo "=== 8. Re-aggregate summary ==="
python3 scripts/aggregate_summary.py > /dev/null
python3 scripts/resolved_exceptions.py
echo "ALL M8 FAST VERIFICATIONS PASSED"
