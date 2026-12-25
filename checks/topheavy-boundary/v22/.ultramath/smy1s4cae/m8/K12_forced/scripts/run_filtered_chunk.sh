#!/bin/bash
# Chunk runner over filtered per-shard case files (a2 <= THRESH), deterministic
# shard assignment idx % 48 from the canonical case file preserved. Engine is
# run with shard 0 of 1 on each shard's filtered rows; existing output keys are
# skipped by the engine. Resumable; wall-budgeted.
set -uo pipefail
cd "$(dirname "$0")/.."
THRESH=${1:?usage: run_filtered_chunk.sh THRESH [BUDGET]}
BUDGET=${2:-3300}
NUM_SHARDS=48
start=$(date +%s)
for idx in $(seq 0 $((NUM_SHARDS-1))); do
  XX=$(printf "%02d" "$idx")
  fcases="work/filters/cases_a2le${THRESH}_shard${XX}.txt"
  out="outputs/shards/shard_${XX}_of_${NUM_SHARDS}.txt"
  if [ ! -f "$fcases" ]; then echo "missing $fcases"; exit 1; fi
  python3 scripts/repair_shard.py "$out" >> logs/repair.log 2>&1 || { echo "repair failed $out"; exit 1; }
  missing=$(python3 scripts/count_missing.py "$fcases" "$out")
  if [ "$missing" -eq 0 ]; then continue; fi
  now=$(date +%s); rem=$((BUDGET - (now - start)))
  if [ "$rem" -le 10 ]; then echo "budget exhausted before shard $idx"; break; fi
  t0=$(date +%s)
  timeout "$rem" ./bin/search_k12_gen --batch "$fcases" data/k12_allowed_full.txt "$out" 0 1 > "logs/filt_${THRESH}_${XX}.stdout" 2> "logs/filt_${THRESH}_${XX}.stderr"
  rc=$?
  t1=$(date +%s)
  lines=0
  if [ -f "$out" ]; then lines=$(wc -l < "$out"); fi
  echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) thresh=$THRESH shard=$idx rc=$rc lines=$lines missing_before=$missing wall_s=$((t1-t0)) budget_s=$BUDGET" >> logs/run_filtered.log
  echo "thresh=$THRESH shard=$idx rc=$rc lines=$lines missing_before=$missing wall_s=$((t1-t0))"
  if [ "$rc" -eq 124 ]; then
    echo "timeout on filtered shard $idx (partial progress saved)"
    break
  fi
  if [ "$rc" -ne 0 ]; then echo "ENGINE ERROR rc=$rc"; exit 1; fi
done
python3 scripts/progress.py > logs/progress_last.log 2>&1
cat logs/progress_last.log
echo RUN_FILTERED_DONE
