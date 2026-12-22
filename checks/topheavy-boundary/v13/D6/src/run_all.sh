#!/usr/bin/env bash
# Reproduction script for member m8 (swarm smxy17cya).
# Default: compile the exact C++ solver, regenerate small positive controls,
# and verify all saved exact search logs / SHA-256 manifests / totals.
# Full:    bash run_all.sh --full  (also regenerates every row list and reruns
#          all 67.3M row searches; ~1-2 h on a shared 4-core VM).
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -march=native -fopenmp -o fast_search fast_search.cpp
g++ -O3 -march=native -o gen_rows gen_rows.cpp
g++ -O3 -march=native -o gen_rows_stream gen_rows_stream.cpp
python3 gen_positive.py
for q in 2 3 4 5 6; do
  OMP_NUM_THREADS=1 ./fast_search "$q" "work/positive/rows_q${q}.txt" 0 > "work/positive/out_q${q}_mode0.txt"
  OMP_NUM_THREADS=1 ./fast_search "$q" "work/positive/rows_q${q}.txt" 1 > "work/positive/out_q${q}_mode1.txt"
done
if [[ "${1:-}" == "--full" ]]; then
  mkdir -p work/m33 results_q10_m32
  ./gen_rows       7  33 21 work/m33/rows_q7_m33.txt
  ./gen_rows       8  33 24 work/m33/rows_q8_m33.txt
  ./gen_rows       9  33 27 work/m33/rows_q9_m33.txt
  ./gen_rows_stream 10 33 30 work/m33/rows_q10_m33.txt
  OMP_NUM_THREADS=2 ./fast_search  7 work/m33/rows_q7_m33.txt  1 > work/m33/search_q7_m33.out
  OMP_NUM_THREADS=2 ./fast_search  8 work/m33/rows_q8_m33.txt  1 > work/m33/search_q8_m33.out
  OMP_NUM_THREADS=2 ./fast_search  9 work/m33/rows_q9_m33.txt  1 > work/m33/search_q9_m33.out
  OMP_NUM_THREADS=2 ./fast_search 10 work/m33/rows_q10_m33.txt 1 > work/m33/search_q10_m33.out
  CH="../../../.ultramath/smxxp4gfx/m8/work/chunks_q10_m32"
  for i in $(seq -w 0 83); do
    OMP_NUM_THREADS=1 ./fast_search 10 "$CH/chunk_00$i" 1 > "results_q10_m32/chunk_00$i.out"
  done
  OMP_NUM_THREADS=1 ./fast_search 10 "$CH/chunk_0000" 0 > work/crosscheck_q10m32_chunk0000_mode0.out
fi
python3 verify.py
