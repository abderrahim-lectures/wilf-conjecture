#!/usr/bin/env bash
# Single reproduction / verification command for D7 (direct Kunz search at
# m=37, q=7,8,9).  Runnable from the repository root:
#   bash research/topheavy-beyond-7/D7_m37/run_all.sh
# Default (exact verifier): recompiles all audited C++ tools from source (the
# binaries are checked byte-identical to the accepted D6 binaries), then runs
# the full exact certificate verifier including SHA-256 of every row list and
# --deep SHA-256 of every shard input (about 5.2 GB).
# --full: additionally regenerates all row lists, reruns verify_rows, every
# exact sharded search (q=7 ~10 min, q=8 ~35 min, q=9 ~75 min on a shared VM),
# positive controls and enumerator cross-checks, then verifies.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p bin
g++ -O3 -march=native -fopenmp -o bin/fast_search src/fast_search.cpp
g++ -O3 -march=native -fopenmp -o bin/fast_search_noblev src/fast_search_noblev.cpp
g++ -O3 -march=native -o bin/gen_rows src/gen_rows.cpp
g++ -O3 -march=native -o bin/gen_rows_stream src/gen_rows_stream.cpp
g++ -O3 -march=native -o bin/verify_rows src/verify_rows.cpp
g++ -O3 -march=native -o bin/compare_multiset src/compare_multiset.cpp

if [[ "${1:-}" == "--full" ]]; then
  mkdir -p work/m37 work/crosscheck work/positive2 work/positive_highq
  ./bin/gen_rows_stream 7 37 21 work/m37/rows_q7_m37.txt
  ./bin/gen_rows_stream 8 37 24 work/m37/rows_q8_m37.txt
  ./bin/gen_rows_stream 9 37 27 work/m37/rows_q9_m37.txt
  for q in 7 8 9; do
    ./bin/verify_rows "$q" "work/m37/rows_q${q}_m37.txt" > "work/m37/verify_rows_q${q}_m37.out"
    bash run_sharded.sh "$q" "work/m37/rows_q${q}_m37.txt" m37 500000 2
  done
  # enumerator cross-checks (sorted gen_rows vs streamed gen_rows_stream)
  mkdir -p .scratch
  ./bin/gen_rows 7 37 21 .scratch/rows_q7_m37_sorted.txt > work/crosscheck/gen_rows_q7_m37_banner.txt
  ./bin/compare_multiset .scratch/rows_q7_m37_sorted.txt work/m37/rows_q7_m37.txt > work/crosscheck/compare_q7_m37.txt
  ./bin/gen_rows 8 37 24 .scratch/rows_q8_m37_sorted.txt > work/crosscheck/gen_rows_q8_m37_banner.txt
  ./bin/compare_multiset .scratch/rows_q8_m37_sorted.txt work/m37/rows_q8_m37.txt > work/crosscheck/compare_q8_m37.txt
  ./bin/gen_rows 7 36 21 .scratch/rows_q7_m36_sorted.txt > work/crosscheck/gen_rows_q7_m36_banner.txt
  ./bin/compare_multiset .scratch/rows_q7_m36_sorted.txt ../../topheavy-beyond-6/D6/work/m36/rows_q7_m36.txt > work/crosscheck/compare_q7_m36_vs_D6.txt
  ./bin/gen_rows 7 33 21 .scratch/rows_q7_m33_sorted.txt > work/crosscheck/gen_rows_q7_m33_banner.txt
  sha256sum .scratch/rows_q7_m33_sorted.txt > work/crosscheck/reproduce_q7_m33_sha.txt
  rm -rf .scratch
  # positive controls
  python3 src/gen_positive2.py work/positive2 6 6
  for q in 2 3 4 5 6; do
    OMP_NUM_THREADS=2 ./bin/fast_search        "$q" "work/positive2/rows_q$q.txt" 0 > "work/positive2/out_q${q}_mode0.txt"
    OMP_NUM_THREADS=2 ./bin/fast_search        "$q" "work/positive2/rows_q$q.txt" 1 > "work/positive2/out_q${q}_mode1.txt"
    OMP_NUM_THREADS=2 ./bin/fast_search_noblev "$q" "work/positive2/rows_q$q.txt" 1 > "work/positive2/out_q${q}_noblev.txt"
  done
  python3 src/gen_positive_highq.py
  for q in 7 8 9 10; do
    OMP_NUM_THREADS=2 ./bin/fast_search        "$q" "work/positive_highq/rows_q$q.txt" 0 > "work/positive_highq/out_q${q}_mode0.txt"
    OMP_NUM_THREADS=2 ./bin/fast_search        "$q" "work/positive_highq/rows_q$q.txt" 1 > "work/positive_highq/out_q${q}_mode1.txt"
    OMP_NUM_THREADS=2 ./bin/fast_search_noblev "$q" "work/positive_highq/rows_q$q.txt" 1 > "work/positive_highq/out_q${q}_noblev.txt"
  done
fi

python3 verify.py --deep
