#!/bin/bash
# Single reproduction/verification command for D5 (complete K=10 forced-both exclusion).
#   bash research/topheavy-beyond-7/D5/run_all.sh --verify   # verifier + controls + slot test
#   bash research/topheavy-beyond-7/D5/run_all.sh --rebuild  # recompiles binaries, then verifies
#   bash research/topheavy-beyond-7/D5/run_all.sh --full     # recompiles, verifies, reruns all
#                                                            # 15,680 cases in 2 deterministic
#                                                            # shards, requires byte-identical output
set -euo pipefail
cd "$(dirname "$0")"
MODE="${1:---verify}"
if [ "$MODE" = "--rebuild" ] || [ "$MODE" = "--full" ]; then
  g++ -O3 -march=native -o outputs/search_k10_batch scripts/search_k10_batch.cpp
  g++ -O3 -march=native -o outputs/search_k9_fast_ref scripts/search_k9_fast_ref.cpp
  g++ -O3 -march=native -o outputs/enum_abstract scripts/enum_abstract_inherited.cpp
  g++ -O3 -march=native -o outputs/analyze_k10 scripts/analyze_k10.cpp
fi
python3 scripts/verify_k10_full.py
python3 scripts/run_controls.py
python3 scripts/test_slot_bound.py
if [ "$MODE" = "--full" ]; then
  rm -rf outputs/shards
  rm -f outputs/search_k10_canonical_reproduced.txt
  python3 scripts/run_search_sharded.py data/k10_cases_full.txt data/k10_allowed_full.txt \
      outputs/search_k10_canonical_reproduced.txt 2 -1
  cmp outputs/search_k10_canonical_reproduced.txt outputs/search_k10_canonical.txt
  sha256sum outputs/search_k10_canonical_reproduced.txt
  echo "FULL 15680-CASE K=10 SEARCH REPRODUCED BYTE-IDENTICALLY"
fi
echo "ALL D5 CHECKS PASSED ($MODE)"
