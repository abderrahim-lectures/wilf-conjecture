#!/bin/bash
# Single reproduction command for member m5 / swarm smxy17cya (direction d4).
# Usage:
#   bash .ultramath/smxy17cya/m5/run_all.sh            # fast exact verification (~10s)
#   bash .ultramath/smxy17cya/m5/run_all.sh --verify   # same
#   bash .ultramath/smxy17cya/m5/run_all.sh --full     # verify + rerun all 648 exact searches
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -march=native -o work/search_k work/search_k.cpp
g++ -O3 -o work/d3_verify work/d3_verify.cpp
./work/d3_verify > work/d3_recomputed.txt
python3 work/verify_d3.py
python3 work/verify_k8_open.py
python3 work/verify_set_formulas.py
python3 work/verify_pruning.py
if [ "${1:-}" = "--full" ]; then
  bash work/repro_k8_full.sh
fi
echo "ALL M5 (smxy17cya) CHECKS PASSED"
