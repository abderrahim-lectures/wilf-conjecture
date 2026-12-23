#!/usr/bin/env bash
# Reproduction script for member m6 audit package (swarm smxz9scs6).
# Usage: bash run_all.sh [--fast]
#   --fast skips the ~6-minute independent Delta=43 pre-SAT classification rerun.
set -euo pipefail
cd "$(dirname "$0")"
echo "=== m6 audit: actual q=9 vectors B/K/A + m1 filter soundness ==="
python3 audit_actual_filters.py 8
echo "=== m6 audit: m1 new filter soundness ==="
python3 audit_m1_newfilter.py
echo "=== m6 audit: full residual m1 filter reimplementation (C++) ==="
g++ -O2 -std=c++17 -o audit_m1_filter audit_m1_filter.cpp
python3 run_audit_m1_filter.py
echo "=== m6 audit: t=35 core analytic checks ==="
python3 audit_t35_core.py
echo "=== m6 audit: d4 t=35 k2df/k2dh aggregate counts ==="
python3 audit_t35_d4.py
echo "=== m6 audit: d4 t=35 small-q survivor audit ==="
python3 audit_t35_smallq.py
echo "=== m6 audit: d4 t=35 settle job classification audit ==="
python3 audit_t35_settle.py
echo "=== m6 audit: m5 analytic lemmas L1/L2/L3 ==="
python3 audit_m5_lemmas.py
echo "=== m6 audit: closure_fast CNF clause-level check ==="
python3 audit_closure_filter.py
echo "=== m6 audit: Lean 4 T35Audit ==="
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean -o T35Audit.olean T35Audit.lean
lean CheckT35.lean
if [ "${1:-}" != "--fast" ]; then
  echo "=== m6 audit: independent Delta=43 pre-SAT classification ==="
  python3 audit_delta43_presat.py
fi
echo "=== m6 audit: t=35 certificate manifests (partial or full) ==="
python3 audit_t35_certs.py --rebuild 20 --solve 2
echo "ALL M6 SWARM6 AUDIT CHECKS COMPLETED"
