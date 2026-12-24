#!/bin/bash
# Full exact reproduction: rebuild binaries, re-run the fresh general-K K=6
# enumeration, analyze_k, Lemma 1-3 reduction, canonical case construction,
# the 8 deterministic search shards, and the positive controls; byte-compare
# every regenerated artifact to the saved canonical files.
set -euo pipefail
cd "$(dirname "$0")/.."
CXX=${CXX:-g++}
rm -rf work/fresh
mkdir -p work/fresh

$CXX -O2 -std=c++17 -o work/fresh/enum_abstract_stream scripts/enum_abstract_stream.cpp
$CXX -O2 -std=c++17 -o work/fresh/analyze_k scripts/analyze_k.cpp
$CXX -O2 -std=c++17 -o work/fresh/search_k6_gen scripts/search_k6_gen.cpp
$CXX -O2 -std=c++17 -o work/fresh/p4zero_all_inherited data/inherited/p4zero_all.cpp
$CXX -O2 -std=c++17 -o work/fresh/search_k11_gen_rebuild_check scripts/search_k11_gen.cpp
for b in enum_abstract_stream analyze_k search_k6_gen p4zero_all_inherited search_k11_gen_rebuild_check; do
  cmp work/fresh/$b bin/$b
done
echo "BINARIES_REBUILT_BYTE_IDENTICAL"

work/fresh/enum_abstract_stream 6 1 > work/fresh/k6_stream.txt
cmp work/fresh/k6_stream.txt data/k6_stream.txt

mkdir -p work/fresh/enum_k6
cp -r data/d3 work/fresh/enum_k6/d3
work/fresh/analyze_k 6 work/fresh/enum_k6 --all < work/fresh/k6_stream.txt > work/fresh/analyze.log 2> work/fresh/analyze.err
for f in k6_all_tuples.txt k6_signatures_all.txt k6_forced.txt k6_survD3.txt k6_cases_full.txt k6_allowed_full.txt; do
  cmp work/fresh/enum_k6/$f data/enum_k6/$f
done
cmp work/fresh/analyze.log logs/analyze_k6.log
cmp work/fresh/analyze.err logs/analyze_k6.err

cp -r work/fresh/enum_k6 work/fresh/reduce_data
python3 scripts/reduce_nonforced.py 6 --d3 exact --datadir work/fresh/reduce_data --write \
  --json work/fresh/reduction_summary.json > work/fresh/reduce.log 2>&1
cmp work/fresh/reduction_summary.json data/enum_k6/reduction_summary.json
cmp work/fresh/reduce_data/k6_nonforced_cases_reduced.txt data/enum_k6/k6_nonforced_cases_reduced.txt
cmp work/fresh/reduce_data/k6_nonforced_allowed_reduced.txt data/enum_k6/k6_nonforced_allowed_reduced.txt

mkdir -p work/fresh/cases
python3 scripts/make_cases_k6.py --enum-dir work/fresh/reduce_data --out-dir work/fresh/cases > work/fresh/make_cases.log 2>&1
cmp work/fresh/cases/k6_nonforced_cases.txt data/k6_nonforced_cases.txt
cmp work/fresh/cases/k6_nonforced_allowed.txt data/k6_nonforced_allowed.txt
cmp work/fresh/cases/k6_forced_cases_search.txt data/k6_forced_cases_search.txt

mkdir -p work/fresh/nonforced_shards
for si in 0 1 2 3 4 5 6 7; do
  sf=$(printf %02d $si)
  work/fresh/search_k6_gen --batch data/k6_nonforced_cases.txt data/k6_nonforced_allowed.txt \
    work/fresh/nonforced_shards/shard_${sf}_of_8.txt $si 8 \
    > work/fresh/shard_${sf}.stdout 2> work/fresh/shard_${sf}.stderr
  cmp work/fresh/nonforced_shards/shard_${sf}_of_8.txt outputs/nonforced_shards/shard_${sf}_of_8.txt
  cmp work/fresh/shard_${sf}.stderr logs/shard_${sf}_of_8.stderr
done
echo "SEARCH_SHARDS_REPRODUCED_BYTE_IDENTICAL"

python3 scripts/run_controls.py > work/fresh/controls.log 2>&1
cmp work/fresh/controls.log logs/controls.log
echo "CONTROLS_REPRODUCED_BYTE_IDENTICAL"
rm -rf work/fresh
echo "FULL_REPRODUCE_OK"
