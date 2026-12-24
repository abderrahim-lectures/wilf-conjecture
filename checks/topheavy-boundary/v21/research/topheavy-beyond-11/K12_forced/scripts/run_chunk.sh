#!/bin/bash
# Deterministic resumable chunk runner for K=12 forced-both exact search.
# Usage: bash scripts/run_chunk.sh [WALL_BUDGET_SECONDS]
# Engine: bin/search_k12_gen (CASE12, K=12 default; compiled -O2 -std=c++17
# from scripts/search_k12_gen.cpp).
# Cases: data/k12_forced_cases_search.txt (116,858 rows, dmax=0).
# Allowed: data/k12_allowed_full.txt (2,122,287 rows).
# Sharding: nonempty-line index idx % 48 == shard_idx.
# Resumable: engine skips keys already present; repair_shard.py drops only a
# trailing partial line from an interrupted write and rejects duplicates.
# Runs shards in order, resuming the earliest incomplete shard; stops when
# the wall budget is exhausted. Every completed case line is flushed by the
# engine, so partial shard progress is preserved.
set -uo pipefail
cd "$(dirname "$0")/.."
BUDGET=${1:-3300}
NUM_SHARDS=${NUM_SHARDS:-48}
CASES=${CASES:-data/k12_forced_cases_search.txt}
ALLOW=${ALLOW:-data/k12_allowed_full.txt}
OUTDIR=${OUTDIR:-outputs/shards}
LOGDIR=${LOGDIR:-logs}
mkdir -p "$OUTDIR" "$LOGDIR"
start=$(date +%s)
for idx in $(seq 0 $((NUM_SHARDS-1))); do
  XX=$(printf "%02d" "$idx")
  out="$OUTDIR/shard_${XX}_of_${NUM_SHARDS}.txt"
  exp=$(sed -n "$((idx+1))p" data/shard_expected_48.txt | awk '{print $2}')
  python3 scripts/repair_shard.py "$out" >> "$LOGDIR/repair.log" 2>&1 || { echo "repair failed $out"; exit 1; }
  lines=0
  if [ -f "$out" ]; then lines=$(wc -l < "$out"); fi
  if [ "$lines" -ge "$exp" ]; then continue; fi
  now=$(date +%s); rem=$((BUDGET - (now - start)))
  if [ "$rem" -le 10 ]; then echo "budget exhausted before shard $idx"; break; fi
  t0=$(date +%s)
  timeout "$rem" ./bin/search_k12_gen --batch "$CASES" "$ALLOW" "$out" "$idx" "$NUM_SHARDS" > "$LOGDIR/shard_${XX}.stdout" 2> "$LOGDIR/shard_${XX}.stderr"
  rc=$?
  t1=$(date +%s)
  lines2=0
  if [ -f "$out" ]; then lines2=$(wc -l < "$out"); fi
  echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) shard=$idx of=$NUM_SHARDS rc=$rc lines=${lines2}/${exp} wall_s=$((t1-t0)) budget_s=$BUDGET" >> "$LOGDIR/run_chunks.log"
  echo "shard $idx rc=$rc lines=${lines2}/${exp} wall_s=$((t1-t0))"
  if [ "$rc" -eq 124 ]; then
    echo "timeout on shard $idx (partial progress saved)"
    break
  fi
  if [ "$rc" -ne 0 ]; then echo "ENGINE ERROR rc=$rc"; exit 1; fi
done
python3 scripts/progress.py > "$LOGDIR/progress_last.log" 2>&1
cat "$LOGDIR/progress_last.log"
echo RUN_CHUNK_DONE
