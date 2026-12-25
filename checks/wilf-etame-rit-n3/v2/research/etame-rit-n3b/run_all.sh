#!/usr/bin/env bash
# Single reproduction command for results/etame-rit-n3b.md.
# Exact integer arithmetic in all certificate assertions.
# Optional env: SKIP_AUDIT=1 (skip the independent audit rerun),
#               RUN_M2_SCAN=1 (include the ~5 min restored m2 realization scan).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
echo "=== [1] m4 equality family P_d / injective-shape classification ==="
bash research/etame-rit-n3b/m4_equality/run_all.sh
echo "=== [2] m7 RIT_m window, simplices, Y_d, exhaustive wall m<=26 ==="
bash research/etame-rit-n3b/m7_ritm/run_all.sh
echo "=== [3] m2 2D sum-graph theorem and odd/even cylinders ==="
bash research/etame-rit-n3b/m2_cyl/run_all.sh
echo "=== [4] m5 minimal wild orbits and uniform certificates ==="
bash research/etame-rit-n3b/m5_minimal/run_all.sh
echo "=== [5] m1 corner bound: two-page theorem, wall m<=30, boxes ==="
bash research/etame-rit-n3b/m1_corner/run_all.sh
echo "=== [6] m8 c=4,5 two-box matching and exact wall m<=23 ==="
bash research/etame-rit-n3b/m8_c45/run_all.sh
echo "=== [7] Lean layers (base, P_r, Y_d, simplex partial) ==="
bash research/etame-rit-n3b/m6_lean/run_all.sh
bash research/etame-rit-n3b/m1_lean_pr/run_all.sh
bash research/etame-rit-n3b/m2_lean_yd/run_all.sh
bash research/etame-rit-n3b/m3_lean_simplex_partial/run_all.sh
if [ "${SKIP_AUDIT:-0}" = "1" ]; then
  echo "=== [8] m3 independent audit skipped (SKIP_AUDIT=1) ==="
else
  echo "=== [8] m3 independent audit ==="
  if [ "${RUN_M2_SCAN:-0}" = "1" ]; then
    (cd research/etame-rit-n3b/m3_audit && bash run_all_audit.sh)
  else
    (cd research/etame-rit-n3b/m3_audit && SKIP_M2=1 bash run_all_audit.sh)
  fi
fi
echo "ALL ETAME-RIT-N3B CHECKS PASSED"
