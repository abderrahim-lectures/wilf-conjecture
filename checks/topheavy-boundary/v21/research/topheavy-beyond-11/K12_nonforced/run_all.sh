#!/bin/bash
# Package run_all.sh for research/topheavy-beyond-11/K12_nonforced
# Usage: bash run_all.sh --saved-only   # verify pinned data + saved shard outputs (~25 s)
#        bash run_all.sh --full          # saved-only + positive controls (needs completed shard 0)
set -euo pipefail
cd "$(dirname "$0")"
MODE=${1:---saved-only}
if [ "$MODE" != "--saved-only" ] && [ "$MODE" != "--full" ]; then
  echo "usage: run_all.sh [--saved-only|--full]" >&2; exit 2
fi
echo "== K12 nonforced package: $MODE =="
if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS
fi
python3 scripts/verify_k12_nonforced.py --shards 32 --write-cert
if [ "$MODE" = "--full" ]; then
  python3 scripts/run_controls.py
fi
echo "RUN_ALL_DONE ($MODE)"
