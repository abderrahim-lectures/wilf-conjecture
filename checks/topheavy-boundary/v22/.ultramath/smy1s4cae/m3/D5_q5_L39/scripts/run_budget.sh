#!/usr/bin/env bash
# Launch two strided exact-search workers for MAX_SECONDS wall budget, wait
# for both to finish their current chunk, then merge the partial state.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
RUN="${1:?run id}"
MAXS="${2:-1500}"
( MAX_SECONDS="$MAXS" NWORKERS=2 WORKER_ID=0 bash scripts/run_search_worker.sh > "logs/search_w0_run${RUN}.out" 2>&1; echo W0_EXIT=$? >> "logs/search_w0_run${RUN}.out" ) &
( MAX_SECONDS="$MAXS" NWORKERS=2 WORKER_ID=1 bash scripts/run_search_worker.sh > "logs/search_w1_run${RUN}.out" 2>&1; echo W1_EXIT=$? >> "logs/search_w1_run${RUN}.out" ) &
wait
echo "== W0"; tail -2 "logs/search_w0_run${RUN}.out"
echo "== W1"; tail -2 "logs/search_w1_run${RUN}.out"
python3 scripts/merge_search.py | tee "logs/merge_search_run${RUN}.out"
date -u
