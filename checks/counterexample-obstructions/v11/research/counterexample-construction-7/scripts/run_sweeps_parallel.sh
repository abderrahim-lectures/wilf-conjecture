#!/usr/bin/env bash
# Run all remaining Delta=43/44 exact CNF shards concurrently (resume-safe).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$ROOT"
BASE=research/counterexample-construction-7
mkdir -p "$BASE/certs" "$BASE/verification/logs" "$BASE/work"
SW=research/counterexample-construction-6/scripts
pids=()
for delta in 43 44; do
  script="$SW/sweep43.py"; [ "$delta" = 44 ] && script="$SW/sweep44.py"
  for shard in 0 1 2 3 4 5 6 7; do
    shardfile="$BASE/work/rem${delta}_${shard}.jsonl"
    out="$BASE/certs/cert${delta}_s${shard}.jsonl"
    [ -s "$shardfile" ] || continue
    need=$(wc -l < "$shardfile")
    have=0; [ -f "$out" ] && have=$(wc -l < "$out")
    if [ "$have" -ge "$need" ]; then continue; fi
    log="$BASE/verification/logs/sweep${delta}_s${shard}.log"
    echo "START delta=$delta shard=$shard have=$have need=$need $(date -u +%H:%M:%S)" >> "$log"
    ( python3 "$script" --shard "$shardfile" --out "$out" --engine pt --solver glucose42 >> "$log" 2>&1
      echo "END delta=$delta shard=$shard $(date -u +%H:%M:%S)" >> "$log" ) &
    pids+=("$!")
  done
done
for p in "${pids[@]}"; do wait "$p"; done
echo "ALL REMAINING SWEEPS DONE $(date -u +%H:%M:%S)" >> "$BASE/verification/logs/driver.log"
