#!/usr/bin/env bash
# Reproduction command for member m1 (swarm smy29yzus), direction d8.
# Run from the repository root:
#   bash .ultramath/smy29yzus/m1/run_all.sh
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p out logs
python3 src/controls.py > logs/controls.out
python3 src/row_scan.py > logs/row_scan.log
python3 src/verify_all.py
echo "RUN_ALL_M1_PASSED"
