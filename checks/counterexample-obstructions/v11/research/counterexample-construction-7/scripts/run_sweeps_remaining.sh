#!/usr/bin/env bash
# Run the remaining Delta=43 and Delta=44 exact CNF sweeps in deterministic
# shards, 4 workers at a time. Exact CNF SAT only; resume-safe.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$ROOT"
BASE=research/counterexample-construction-7
mkdir -p "$BASE/certs" "$BASE/verification/logs" "$BASE/work"
SW=research/counterexample-construction-6/scripts
run_shard() {
  local delta="$1" shard="$2"
  local script="$SW/sweep43.py"; [ "$delta" = 44 ] && script="$SW/sweep44.py"
  local out="$BASE/certs/cert${delta}_s${shard}.jsonl"
  local log="$BASE/verification/logs/sweep${delta}_s${shard}.log"
  echo "START delta=$delta shard=$shard $(date -u +%H:%M:%S)" >> "$log"
  python3 "$script" --shard "$BASE/work/rem${delta}_${shard}.jsonl" \
      --out "$out" --engine pt --solver glucose42 >> "$log" 2>&1
  echo "END delta=$delta shard=$shard $(date -u +%H:%M:%S)" >> "$log"
}
for delta in 43 44; do
  for batch in 0 1; do
    pids=()
    for j in 0 1 2 3; do
      shard=$((batch*4 + j))
      if [ -s "$BASE/work/rem${delta}_${shard}.jsonl" ]; then
        run_shard "$delta" "$shard" &
        pids+=("$!")
      fi
    done
    for p in "${pids[@]}"; do wait "$p"; done
    echo "DONE batch delta=$delta batch=$batch $(date -u +%H:%M:%S)" >> "$BASE/verification/logs/driver.log"
  done
done
echo "ALL REMAINING SWEEPS DONE $(date -u +%H:%M:%S)" >> "$BASE/verification/logs/driver.log"
