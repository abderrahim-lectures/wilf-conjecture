#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
LOGDIR="results/verification"
mkdir -p "$LOGDIR"
run() {
  local name="$1"; shift
  echo "== $name =="
  "$@" > "$LOGDIR/structured-d-2-$name.out" 2>&1
  tail -n 3 "$LOGDIR/structured-d-2-$name.out"
}
run coordinator python3 research/structured-d-2/coordinator/verify_coordinator2.py
run n3_witnesses python3 research/structured-d-2/coordinator/verify_n3_witnesses.py
run n3_attainments python3 research/structured-d-2/coordinator/verify_n3_attainments.py
run m6_coordinator python3 research/structured-d-2/coordinator/verify_m6_coordinator.py
run m7 bash research/structured-d-2/m7/run.sh
run m2 bash research/structured-d-2/m2/run.sh
run m8 bash research/structured-d-2/m8/run.sh
run m6 bash research/structured-d-2/m6/run.sh
run m1 bash research/structured-d-2/m1/run.sh
run m4 bash research/structured-d-2/m4/run.sh
run m5 python3 research/structured-d-2/m5/verify.py
run m3 bash research/structured-d-2/m3/run.sh
echo "STRUCTURED-D-2 PACKAGE: ALL EXACT CHECKS PASSED"
