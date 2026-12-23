#!/usr/bin/env bash
# Single verification / reproduction command for D9: direct Kunz (q,m)=(10,37).
# Default: fast exact saved-state verification (no 8.6 GB rehash).
# --deep: additionally re-hash all 280 prior row shards and the concatenated
#         139,661,324-row list against the recorded SHA-256.
# --saved-only: same as default (fast).
# --full: resume the deterministic single-threaded shard search over remaining
#         shards (reads read-only prior row shards in place; writes logs in
#         this D9 package), then aggregate, sample-rerun, and verify --deep.
# --require-complete: verifier fails unless all 280/280 shards are complete.
set -euo pipefail
cd "$(dirname "$0")"
MODE="${1:---saved-only}"
case "$MODE" in
  --saved-only) python3 scripts/verify.py ;;
  --deep) python3 scripts/verify.py --deep ;;
  --require-complete) python3 scripts/verify.py --require-complete ;;
  --full)
    BUDGET="${BUDGET:-0}" bash scripts/run_search_m37.sh
    OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}" ./bin/fast_search 10 \
      "$(cd ../../topheavy-beyond-8/D10_m37_q10/work/m37/shards_rows_q10_m37 && pwd)/s_0000.txt" 1 \
      > work/m37/rerun_s_0000.out
    python3 scripts/aggregate_m37.py
    python3 scripts/verify.py --deep
    ;;
  *) echo "unknown option $MODE" >&2; exit 2 ;;
esac
