#!/usr/bin/env bash
# Resumable driver for remaining (q,m)=(10,37) shards s_0090..s_0279 using the
# unmodified D9 scripts/run_search_m37.sh (audited fast_search mode 1,
# single-threaded, exact integer arithmetic, no node cap).  Reads regenerated
# shards via symlinks in the prior beyond-8 directory; writes canonical DONE
# logs to research/topheavy-beyond-9/D9/work/m37/logs_rows_q10_m37 and a new
# tee log under research/topheavy-beyond-10/D9/logs/.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
D9="$REPO/research/topheavy-beyond-9/D9"
PREV8="$REPO/research/topheavy-beyond-8/D10_m37_q10"
SH="$HERE/work/m37/shards_rows_q10_m37"
BUDGET="${BUDGET:-3300}"
MAX_SHARDS="${MAX_SHARDS:-0}"
STAMP=$(date +%s)
LOG="$HERE/logs/search_run_${STAMP}.log"
echo "WRAPPER_START epoch=$STAMP budget=$BUDGET max_shards=$MAX_SHARDS" | tee "$LOG"
set +e
OMP_NUM_THREADS=1 BUDGET="$BUDGET" MAX_SHARDS="$MAX_SHARDS" \
  PRIOR="$PREV8" SHARD_DIR="$SH" \
  bash "$D9/scripts/run_search_m37.sh" 2>&1 | tee -a "$LOG"
rc=${PIPESTATUS[0]}
set -e
echo "WRAPPER_END epoch=$(date +%s) rc=$rc log=$LOG" | tee -a "$LOG"
exit "$rc"
