#!/bin/bash
# Single reproduction / verification command for the K=6 general-K package
# research/topheavy-beyond-11/K6_general/.
#
#   bash run_all.sh --saved-only   # exact saved verification (~5 s):
#                                  #   SHA256SUMS manifest check,
#                                  #   verify_k6_general.py --saved-only
#                                  #   (pins, independent re-enumeration,
#                                  #    forced/nonforced reduction, all 272 search
#                                  #    lines, 34 witnesses, 27 structural
#                                  #    exclusions, controls, inherited p4zero_all).
#   bash run_all.sh --full         # rebuilds binaries and re-runs the fresh
#                                  #   enumeration 6 1, analyze_k, Lemma 1-3
#                                  #   reduction, case construction, 8 search
#                                  #   shards and controls into work/fresh,
#                                  #   byte-comparing everything, then runs the
#                                  #   saved-only verification.
set -euo pipefail
cd "$(dirname "$0")"
MODE=${1:-saved}
mkdir -p logs work

case "$MODE" in
  --saved-only|saved|"")
    python3 scripts/verify_k6_general.py --saved-only | tee logs/verify_saved.log
    sha256sum -c SHA256SUMS > logs/sha256_check.log
    echo "K6_GENERAL_SHA256SUMS_OK"
    echo "K6_GENERAL_RUN_ALL_PASSED"
    ;;
  --full)
    bash scripts/full_reproduce.sh > logs/full_reproduce.log 2>&1
    tail -5 logs/full_reproduce.log
    python3 scripts/verify_k6_general.py --saved-only | tee logs/verify_saved.log
    sha256sum -c SHA256SUMS > logs/sha256_check.log
    echo "K6_GENERAL_SHA256SUMS_OK"
    echo "K6_GENERAL_RUN_ALL_PASSED"
    ;;
  *)
    echo "usage: bash run_all.sh [--saved-only|--full]" >&2
    exit 2
    ;;
esac
