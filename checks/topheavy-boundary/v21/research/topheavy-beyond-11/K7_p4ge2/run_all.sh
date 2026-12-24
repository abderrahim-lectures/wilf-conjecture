#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"

MODE="${1:-full}"
if [[ "$MODE" != "--saved-only" && "$MODE" != "--full" && "$MODE" != "full" ]]; then
  echo "usage: $0 [--saved-only|--full]" >&2
  exit 2
fi

if [[ "$MODE" == "--saved-only" ]]; then
  python3 scripts/verify_p4ge2.py | tee logs/verify_saved.log
  sha256sum -c SHA256SUMS
  echo "RUN_ALL_SAVED_ONLY_PASSED"
  exit 0
fi

# Full mode: rebuild deterministically, rerun the unpruned-vs-pruned control,
# rerun the inherited search for p4=1..5 into temporary logs, compare every
# non-timing byte with the saved exact logs, clean temporaries, verify manifest.
echo "[full] compiling inherited sources"
g++ -O3 -fopenmp -o bin/search_nearmiss scripts/search_nearmiss.cpp
g++ -O3 -fopenmp -o bin/test_pruning scripts/test_pruning.cpp
echo "[full] running pruning cross-check control"
./bin/test_pruning > logs/full_test_pruning.tmp.log 2>&1
diff -u logs/test_pruning.log logs/full_test_pruning.tmp.log
rm -f logs/full_test_pruning.tmp.log

echo "[full] running exact search p4=1..5 (temporary logs)"
rm -f logs/full_search.tmp.out logs/full_search.tmp.stdout logs/full_search.tmp.stderr
OMP_NUM_THREADS=1 ./bin/search_nearmiss data/k7_p4ge2_cases.txt 1 logs/full_search.tmp.out 0 10 \
  > logs/full_search.tmp.stdout 2> logs/full_search.tmp.stderr
python3 scripts/compare_runs.py \
  logs/search_p4ge2.stderr logs/full_search.tmp.stderr \
  logs/search_p4ge2.out logs/full_search.tmp.out \
  logs/search_p4ge2.stdout logs/full_search.tmp.stdout
rm -f logs/full_search.tmp.out logs/full_search.tmp.stdout logs/full_search.tmp.stderr

python3 scripts/verify_p4ge2.py | tee logs/verify_saved.log
sha256sum -c SHA256SUMS
echo "RUN_ALL_FULL_PASSED"
