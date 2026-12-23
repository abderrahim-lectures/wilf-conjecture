#!/usr/bin/env bash
# Single reproduction command for research/topheavy-beyond-10/D5_reduce.
# Exact integer/SHA-256 only; reads the prior D5 package read-only.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
rm -rf .scratch
mkdir -p .scratch
g++ -O3 -std=c++17 -o .scratch/lvl1_check lvl1_check.cpp
.scratch/lvl1_check \
  ../../topheavy-beyond-9/D5_q5_L38/cells/q5_L38/width_feasible_q5_L38.txt \
  .scratch/fail_lvl1_rows.txt > .scratch/lvl1_result.txt
cmp .scratch/lvl1_result.txt lvl1_result.txt
[ ! -s .scratch/fail_lvl1_rows.txt ]
python3 reduction_tests.py > .scratch/reduction_tests.out
cmp .scratch/reduction_tests.out reduction_tests.out
OMP_NUM_THREADS=1 python3 verify_d5_structural.py --controls > .scratch/verify_d5_structural.out
cmp .scratch/verify_d5_structural.out verify_d5_structural.log
rm -rf .scratch __pycache__
echo D5_REDUCE_RUN_ALL_PASSED
