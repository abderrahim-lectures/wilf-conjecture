#!/bin/bash
# Run resume_cap.py over a shard list with a global wall budget, slicing each
# shard at PER_SHARD seconds. Usage: run_round.sh CAP GLOBAL_BUDGET PER_SHARD "SHARDS"
set -uo pipefail
cd "$(dirname "$0")/.."
CAP=$1; GB=$2; PS=$3; SHARDS=($4)
T0=$(date +%s)
for s in "${SHARDS[@]}"; do
  now=$(date +%s); rem=$((GB-(now-T0)))
  if [ "$rem" -le 10 ]; then echo "ROUND_BUDGET_EXHAUSTED cap=$CAP at shard $s"; exit 0; fi
  b=$PS; [ "$rem" -lt "$b" ] && b=$rem
  python3 scripts/resume_cap.py "$CAP" "$s" "$b" >> logs/round_${CAP}_$$.out 2>&1
  tail -1 logs/round_${CAP}_$$.out
done
echo "ROUND_DONE cap=$CAP"
