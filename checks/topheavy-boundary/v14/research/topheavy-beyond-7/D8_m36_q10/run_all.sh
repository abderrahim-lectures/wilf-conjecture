#!/usr/bin/env bash
# Single reproduction / verification command for D8: direct Kunz cell (q,m)=(10,36).
# Default (fast, exact): recompile all audited C++ tools from source (verify.py
# asserts byte-identical binary SHA-256 to the accepted D6 tools), then run the
# full exact certificate verifier: re-hash all 198 shard files and their
# SHA-256 manifests, verify the concatenated row-list SHA-256 and line count,
# row-verifier log, all 198 DONE logs/totals, canonical log SHA, sample rerun
# and positive controls.
# --full: additionally regenerate the row list (if absent), rerun verify_rows,
# deterministic 500k-row split, all resumable shard searches (completed logs are
# reused), positive controls and the sample shard rerun, then verify.
set -euo pipefail
cd "$(dirname "$0")"
THR="${OMP_NUM_THREADS:-2}"
mkdir -p bin work/m36 work/positive2 work/positive_highq
g++ -O3 -march=native -fopenmp -o bin/fast_search src/fast_search.cpp
g++ -O3 -march=native -fopenmp -o bin/fast_search_noblev src/fast_search_noblev.cpp
g++ -O3 -march=native -o bin/gen_rows src/gen_rows.cpp
g++ -O3 -march=native -o bin/gen_rows_stream src/gen_rows_stream.cpp
g++ -O3 -march=native -o bin/verify_rows src/verify_rows.cpp
g++ -O3 -march=native -o bin/compare_multiset src/compare_multiset.cpp

if [[ "${1:-}" == "--full" ]]; then
  MAINDIR=work/m36
  ROWS=98753235
  ROW_SHA=8290b6bfcf664afdcd3e77a41eb96450102b7a51ae63ae46eebd55d6c3c4ada7
  if [ ! -f "$MAINDIR/rows_q10_m36.txt" ]; then
    ./bin/gen_rows_stream 10 36 30 "$MAINDIR/rows_q10_m36.txt"
  fi
  got=$(sha256sum "$MAINDIR/rows_q10_m36.txt" | awk '{print $1}')
  if [ "$got" != "$ROW_SHA" ]; then
    echo "row-list SHA mismatch: $got != $ROW_SHA" >&2; exit 1
  fi
  ./bin/verify_rows 10 "$MAINDIR/rows_q10_m36.txt" > "$MAINDIR/verify_rows_q10_m36.out"
  grep -qx "VERIFY_ROWS PASS q=10 rows=98753235" "$MAINDIR/verify_rows_q10_m36.out"
  SH="$MAINDIR/shards_rows_q10_m36"
  if [ ! -f "$SH/.split_done" ]; then
    mkdir -p "$SH"
    rm -f "$SH"/s_*.txt "$SH"/SHA256SUMS "$SH"/.split_done
    split -l 500000 -d -a 4 --additional-suffix=.txt "$MAINDIR/rows_q10_m36.txt" "$SH/s_"
    ( cd "$SH" && sha256sum s_*.txt > SHA256SUMS )
    touch "$SH/.split_done"
  fi
  # confirm shards concatenate to the exact full row list, then drop the duplicate
  got2=$(cat "$SH"/s_*.txt | sha256sum | awk '{print $1}')
  if [ "$got2" != "$ROW_SHA" ]; then
    echo "concatenated shard SHA mismatch: $got2 != $ROW_SHA" >&2; exit 1
  fi
  nl=$(cat "$SH"/s_*.txt | wc -l)
  if [ "$nl" != "$ROWS" ]; then echo "line count mismatch $nl != $ROWS" >&2; exit 1; fi
  rm -f "$MAINDIR/rows_q10_m36.txt"
  bash run_sharded.sh 10 "$MAINDIR/rows_q10_m36.txt" m36 500000 "$THR"
  OMP_NUM_THREADS="$THR" ./bin/fast_search 10 "$SH/s_0000.txt" 1 > "$MAINDIR/rerun_s_0000.out"
  # positive controls: genuine semigroups, compare mode 0 / mode 1 / Blev-disabled
  python3 src/gen_positive2.py work/positive2 6 6
  for q in 2 3 4 5 6; do
    OMP_NUM_THREADS="$THR" ./bin/fast_search        "$q" "work/positive2/rows_q$q.txt" 0 > "work/positive2/out_q${q}_mode0.txt"
    OMP_NUM_THREADS="$THR" ./bin/fast_search        "$q" "work/positive2/rows_q$q.txt" 1 > "work/positive2/out_q${q}_mode1.txt"
    OMP_NUM_THREADS="$THR" ./bin/fast_search_noblev "$q" "work/positive2/rows_q$q.txt" 1 > "work/positive2/out_q${q}_noblev.txt"
  done
  python3 src/gen_positive_highq.py
  for q in 7 8 9 10; do
    OMP_NUM_THREADS="$THR" ./bin/fast_search        "$q" "work/positive_highq/rows_q$q.txt" 0 > "work/positive_highq/out_q${q}_mode0.txt"
    OMP_NUM_THREADS="$THR" ./bin/fast_search        "$q" "work/positive_highq/rows_q$q.txt" 1 > "work/positive_highq/out_q${q}_mode1.txt"
    OMP_NUM_THREADS="$THR" ./bin/fast_search_noblev "$q" "work/positive_highq/rows_q$q.txt" 1 > "work/positive_highq/out_q${q}_noblev.txt"
  done
fi

python3 verify.py --deep
