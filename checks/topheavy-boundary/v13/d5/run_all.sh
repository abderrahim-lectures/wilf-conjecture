#!/bin/bash
# Single reproduction command for D5 (K=9 forced-both exclusion + K=10 partial).
#   bash run_all.sh --verify     # verifies all saved certificates (~1-2 min)
#   bash run_all.sh --rebuild    # recompiles binaries, then verifies
#   bash run_all.sh --full       # recompiles, verifies, and deterministically reruns
#                                # the full 4163-case K=9 search (~25 min wall under load)
set -euo pipefail
cd "$(dirname "$0")"
MODE="${1:---verify}"
if [ "$MODE" = "--rebuild" ] || [ "$MODE" = "--full" ]; then
  g++ -O3 -march=native -o outputs/search_k9_fast scripts/search_k9_fast.cpp
  g++ -O3 -march=native -o outputs/search_k_inherited scripts/search_k_inherited.cpp
  g++ -O3 -march=native -o outputs/enum_abstract scripts/enum_abstract_inherited.cpp
  g++ -O3 -march=native -o outputs/analyze_k10 scripts/analyze_k10.cpp
fi
python3 scripts/verify_k9_final.py
python3 scripts/crosscheck_k9.py
python3 scripts/verify_k10_partial.py
if [ "$MODE" = "--full" ]; then
  rm -f outputs/search_canonical_reproduced.txt
  ./outputs/search_k9_fast --batch data/k9_cases_full.txt data/k9_allowed_full.txt \
      outputs/search_canonical_reproduced.txt 0 2 2> logs/search_repro_shard0.log &
  p0=$!
  ./outputs/search_k9_fast --batch data/k9_cases_full.txt data/k9_allowed_full.txt \
      outputs/search_canonical_reproduced.txt 1 2 2> logs/search_repro_shard1.log &
  p1=$!
  wait $p0; wait $p1
  cmp outputs/search_canonical_reproduced.txt outputs/search_canonical.txt
  sha256sum outputs/search_canonical_reproduced.txt
  echo "FULL 4163-CASE K=9 SEARCH REPRODUCED BYTE-IDENTICALLY"
fi
echo "ALL D5 CHECKS PASSED ($MODE)"
