#!/usr/bin/env bash
# Deterministic resumable budgeted K=13 search over 64 fixed shards (idx mod 64).
# Two disjoint workers (even/odd shards) each cycle through their shard list,
# invoking the exact engine with per-call timeout CHUNK seconds until the shared
# wall deadline. Outputs persist per shard; engine skips completed keys.
# Usage: run_search_budget.sh KIND TOTAL_SECONDS CHUNK_SECONDS
set -uo pipefail
cd "$(dirname "$0")/.."
KIND=$1; BUDGET=$2; CHUNK=$3
NS=64
OUTDIR=outputs/${KIND}/shards
LOGDIR=logs/search_${KIND}
mkdir -p "$OUTDIR" "$LOGDIR"
DEADLINE=$(( $(date +%s) + BUDGET ))
worker() {
  local wid=$1
  local -a shards=()
  if [ "$wid" = "0" ]; then
    for s in $(seq 0 2 $((NS-1))); do shards+=("$s"); done
  else
    for s in $(seq 1 2 $((NS-1))); do shards+=("$s"); done
  fi
  while [ "$(date +%s)" -lt "$DEADLINE" ]; do
    for s in "${shards[@]}"; do
      local now=$(date +%s); local rem=$((DEADLINE-now))
      [ "$rem" -le 3 ] && return 0
      local t=$CHUNK; [ "$rem" -lt "$t" ] && t=$rem
      local XX=$(printf "%02d" "$s")
      local out="$OUTDIR/shard_${XX}_of_${NS}.txt"
      python3 scripts/repair_shard_k13.py "$out" >> "$LOGDIR/repair_${wid}.log" 2>&1 || { echo "REPAIR FAIL $out" >> "$LOGDIR/run.log"; return 1; }
      local t0=$(date +%s)
      if [ "$KIND" = "forced" ]; then
        timeout "$t" ./bin/search_k13_gen --batch data/k13_forced_cases_search.txt work/allow_shards_forced_64/allow_${XX}.txt "$out" "$s" "$NS" \
          > "$LOGDIR/shard_${XX}_${wid}.stdout" 2> "$LOGDIR/shard_${XX}_${wid}.stderr"
      else
        timeout "$t" ./bin/search_k13_gen --batch work/proc_nonforced_64/proc_${XX}_of_${NS}.txt work/allow_shards_nonforced_64/allow_${XX}.txt "$out" 0 1 \
          > "$LOGDIR/shard_${XX}_${wid}.stdout" 2> "$LOGDIR/shard_${XX}_${wid}.stderr"
      fi
      local rc=$?
      python3 scripts/repair_shard_k13.py "$out" >> "$LOGDIR/repair_${wid}.log" 2>&1 || { echo "REPAIR2 FAIL $out" >> "$LOGDIR/run.log"; return 1; }
      local t1=$(date +%s)
      local lines=0; [ -f "$out" ] && lines=$(wc -l < "$out")
      echo "$(date -u +%FT%TZ) kind=$KIND worker=$wid shard=$s rc=$rc chunk_s=$t lines=$lines wall_s=$((t1-t0))" >> "$LOGDIR/run_${wid}.log"
    done
  done
}
worker 0 &
P0=$!
worker 1 &
P1=$!
wait $P0 || true
wait $P1 || true
echo "SEARCH_BUDGET_DONE kind=$KIND"
