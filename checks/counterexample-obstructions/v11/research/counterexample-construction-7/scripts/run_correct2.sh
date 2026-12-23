#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"; cd "$ROOT"
BASE=research/counterexample-construction-7
delta="$1"; lo="$2"; hi="$3"
declare -a pids=()
for i in $(seq "$lo" "$hi"); do
  shardfile="$BASE/work/corr2${delta}_${i}.jsonl"
  [ -s "$shardfile" ] || continue
  out="$BASE/certs_correct/cert${delta}_c2${i}.jsonl"
  log="$BASE/verification/logs/correct2_${delta}_${i}.log"
  mkdir -p "$BASE/certs_correct" "$BASE/verification/logs"
  echo "START delta=$delta shard=$i $(date -u +%H:%M:%S)" >> "$log"
  ( python3 "$BASE/scripts/sweep_correct.py" --delta "$delta" --shard "$shardfile" --out "$out" --solver glucose42 >> "$log" 2>&1
    echo "END delta=$delta shard=$i $(date -u +%H:%M:%S)" >> "$log" ) &
  pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
echo "CORRECT2 SWEEP DONE delta=$delta $lo..$hi $(date -u +%H:%M:%S)" >> "$BASE/verification/logs/driver.log"
