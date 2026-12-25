#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .scratch data
echo '[build] compiling exact_search.cpp'
g++ -O3 -std=c++17 src/exact_search.cpp -o .scratch/exact_search
echo '[1/5] generating exhaustive D<=4 data (rebuilds wild_D4.txt, summary_D4.json)'
python3 src/gen_data.py > .scratch/gen_data.out
echo '[2/5] writing exact family tables'
python3 src/make_tables.py
echo '[3/5] exact C++ search: injectivity mod |X| on all k=3 wild shapes'
.scratch/exact_search inj_wild data/wild_D4.txt | tee data/exact_search_inj.txt
echo '[4/5] exact C++ search: RIT_m at minimal injective modulus on all wild shapes'
.scratch/exact_search ritm_wild data/wild_D4.txt | tee data/exact_search_ritm.txt
echo '[5/5] Python exact verification of families, counterexamples, controls and data'
python3 src/verify_families.py | tee data/verify_families.out
sha256sum data/summary_D4.json data/wild_D4.txt data/simplex_table.csv \
  data/book_table.csv data/slab_table.csv data/two_box_table.csv \
  data/exact_search_inj.txt data/exact_search_ritm.txt data/verify_families.out \
  > data/SHA256SUMS
echo '[done] SHA-256 sums:'
cat data/SHA256SUMS
