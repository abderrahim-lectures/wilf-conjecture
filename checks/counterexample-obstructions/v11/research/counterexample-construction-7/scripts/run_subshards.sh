#!/usr/bin/env bash
# Run disjoint subshards: args: delta lo hi
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"; cd "$ROOT"
BASE=research/counterexample-construction-7
SW=research/counterexample-construction-6/scripts
delta="$1"; lo="$2"; hi="$3"
script="$SW/sweep43.py"; [ "$delta" = 44 ] && script="$SW/sweep44.py"
pids=()
for i in $(seq "$lo" "$hi"); do
  shardfile="$BASE/work/sub${delta}_${i}.jsonl"
  [ -s "$shardfile" ] || continue
  out="$BASE/certs/cert${delta}_sub${i}.jsonl"
  log="$BASE/verification/logs/sweep${delta}_sub${i}.log"
  echo "START delta=$delta sub=$i $(date -u +%H:%M:%S)" >> "$log"
  ( python3 "$script" --shard "$shardfile" --out "$out" --engine pt --solver glucose42 >> "$log" 2>&1
    echo "END delta=$delta sub=$i $(date -u +%H:%M:%S)" >> "$log" ) &
  pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
echo "SUBSHARDS DONE delta=$delta $lo..$hi $(date -u +%H:%M:%S)" >> "$BASE/verification/logs/driver.log"
