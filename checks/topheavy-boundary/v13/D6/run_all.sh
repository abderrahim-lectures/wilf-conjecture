#!/usr/bin/env bash
# Single reproduction / verification command for D6 (direct Kunz m=34,35 q=7..10).
# Default (fast, exact): recompile all audited C++ tools from source (byte-identical
# binaries are checked by verify.py), then run the full exact certificate verifier
# including SHA-256 of every row list and --deep SHA-256 of every shard input.
# --full: additionally regenerate all row lists (including partial m=36 q=7..9),
# rerun verify_rows and every exact sharded search (about 4-5 hours on a shared
# VM), rerun positive controls and enumerator cross-checks, then verify.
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
  mkdir -p work/m34 work/m35 work/crosscheck
  ./bin/gen_rows_stream 7 34 21 work/m34/rows_q7_m34.txt
  ./bin/gen_rows_stream 8 34 24 work/m34/rows_q8_m34.txt
  ./bin/gen_rows_stream 9 34 27 work/m34/rows_q9_m34.txt
  ./bin/gen_rows_stream 10 34 30 work/m34/rows_q10_m34.txt
  ./bin/gen_rows_stream 7 35 21 work/m35/rows_q7_m35.txt
  ./bin/gen_rows_stream 8 35 24 work/m35/rows_q8_m35.txt
  ./bin/gen_rows_stream 9 35 27 work/m35/rows_q9_m35.txt
  ./bin/gen_rows_stream 10 35 30 work/m35/rows_q10_m35.txt
  ./bin/gen_rows_stream 7 36 21 work/m36/rows_q7_m36.txt
  ./bin/gen_rows_stream 8 36 24 work/m36/rows_q8_m36.txt
  ./bin/gen_rows_stream 9 36 27 work/m36/rows_q9_m36.txt
  for m in 34 35; do
    for q in 7 8 9 10; do
      ./bin/verify_rows "$q" "work/m$m/rows_q${q}_m$m.txt" > "work/m$m/verify_rows_q${q}_m$m.out"
      bash run_sharded.sh "$q" "work/m$m/rows_q${q}_m$m.txt" "m$m" 500000 2
    done
  done
  for q in 7 8 9; do
    ./bin/verify_rows "$q" "work/m36/rows_q${q}_m36.txt" > "work/m36/verify_rows_q${q}_m36.out"
    bash run_sharded.sh "$q" "work/m36/rows_q${q}_m36.txt" "m36" 500000 2
  done
  # enumerator cross-checks (sorted gen_rows vs streamed gen_rows_stream)
  ./bin/gen_rows 7 34 21 .scratch_rows_q7_m34_sorted.txt >/dev/null
  ./bin/compare_multiset .scratch_rows_q7_m34_sorted.txt work/m34/rows_q7_m34.txt > work/crosscheck/compare_q7_m34.txt
  rm -f .scratch_rows_q7_m34_sorted.txt
  ./bin/gen_rows 7 35 21 .scratch_rows_q7_m35_sorted.txt >/dev/null
  ./bin/compare_multiset .scratch_rows_q7_m35_sorted.txt work/m35/rows_q7_m35.txt > work/crosscheck/compare_q7_m35.txt
  rm -f .scratch_rows_q7_m35_sorted.txt
  ./bin/gen_rows 8 34 24 .scratch_rows_q8_m34_sorted.txt >/dev/null
  ./bin/compare_multiset .scratch_rows_q8_m34_sorted.txt work/m34/rows_q8_m34.txt > work/crosscheck/compare_q8_m34.txt
  rm -f .scratch_rows_q8_m34_sorted.txt
  ./bin/gen_rows 8 35 24 .scratch_rows_q8_m35_sorted.txt >/dev/null
  ./bin/compare_multiset .scratch_rows_q8_m35_sorted.txt work/m35/rows_q8_m35.txt > work/crosscheck/compare_q8_m35.txt
  rm -f .scratch_rows_q8_m35_sorted.txt
  ./bin/gen_rows 7 33 21 .scratch_rows_q7_m33_sorted.txt > work/crosscheck/reproduce_q7_m33_banner.txt
  sha256sum .scratch_rows_q7_m33_sorted.txt > work/crosscheck/reproduce_q7_m33_sha.txt
  rm -f .scratch_rows_q7_m33_sorted.txt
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
