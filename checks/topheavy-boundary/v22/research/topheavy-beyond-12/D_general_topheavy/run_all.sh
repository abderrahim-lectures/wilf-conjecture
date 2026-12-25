#!/usr/bin/env bash
# Single reproduction command for the general top-heavy obstruction package.
# Usage:
#   bash run_all.sh --saved-only   # verify saved exact artifacts (~5 s)
#   bash run_all.sh                # full rerun of all exact computations
set -euo pipefail
cd "$(dirname "$0")"
MODE="${1:---full}"
mkdir -p work
if [ "$MODE" = "--saved-only" ]; then
  python3 src/verify_families.py > work/families_run.out
  python3 src/verify_artifacts.py | tee work/verify_saved_only.out
  echo "GENERAL_TOPHEAVY_SAVED_ONLY_PASSED"
  exit 0
fi
python3 src/enumerate_controls.py | tee work/controls_run.out
python3 src/verify_families.py | tee work/families_run.out
python3 src/run_prop62.py | tee work/prop62_run.out
python3 src/delta_sharpness.py | tee work/delta_run.out
python3 src/obstructions_extra.py | tee work/obstructions_extra_run.out
python3 src/verify_artifacts.py | tee work/verify_full.out
echo "GENERAL_TOPHEAVY_FULL_PASSED"
