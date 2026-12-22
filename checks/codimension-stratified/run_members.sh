#!/usr/bin/env bash
# Run every verifier of the codimension-stratified package (Paper 26).
set -euo pipefail
cd "$(dirname "$0")"
LOGDIR="results/verification"
mkdir -p "$LOGDIR"
run() {
  local name="$1"; shift
  echo "== $name =="
  "$@" > "$LOGDIR/structured-d-2-$name.out" 2>&1
  tail -n 3 "$LOGDIR/structured-d-2-$name.out"
}
run m1 bash m1/run.sh
run m2 bash m2/run.sh
run m3 bash m3/run.sh
run m4 bash m4/run.sh
run m5 python3 m5/verify.py
run m6 bash m6/run.sh
run m7 bash m7/run.sh
run m8 bash m8/run.sh
echo "CODIMENSION-STRATIFIED PACKAGE: ALL EXACT CHECKS PASSED"
