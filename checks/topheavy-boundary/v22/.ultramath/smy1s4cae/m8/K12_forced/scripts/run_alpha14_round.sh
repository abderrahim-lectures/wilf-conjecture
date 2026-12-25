#!/bin/bash
# Deterministic resumable alpha_2=14 residual runner.
# Usage: bash scripts/run_alpha14_round.sh "SHARD_LIST" [BUDGET]
# SHARD_LIST is a space-separated list of canonical shard indices (0..47).
# Each filtered case file work/filters14/cases_a2eq14_shardXX.txt contains
# exactly the canonical rows of shard XX with alpha_2=14, in canonical order.
set -uo pipefail
cd "$(dirname "$0")/.."
LIST=${1:?usage: run_alpha14_round.sh "SHARD_LIST" [BUDGET]}
BUDGET=${2:-3300}
NUM_SHARDS=48
start=$(date +%s)
for idx in $LIST; do
  XX=$(printf "%02d" "$idx")
  fcases="work/filters14/cases_a2eq14_shard${XX}.txt"
  out="outputs/shards/shard_${XX}_of_${NUM_SHARDS}.txt"
  if [ ! -f "$fcases" ]; then echo "missing $fcases"; exit 1; fi
  python3 scripts/repair_shard.py "$out" >> logs/repair.log 2>&1 || { echo "repair failed $out"; exit 1; }
  missing=$(python3 scripts/count_missing.py "$fcases" "$out")
  if [ "$missing" -eq 0 ]; then continue; fi
  now=$(date +%s); rem=$((BUDGET - (now - start)))
  if [ "$rem" -le 15 ]; then echo "budget exhausted before shard $idx"; break; fi
  t0=$(date +%s)
  timeout "$rem" ./bin/search_k12_gen --batch "$fcases" data/k12_allowed_full.txt "$out" 0 1 > /dev/null 2> "logs/filt14_${XX}.stderr"
  rc=$?
  t1=$(date +%s)
  lines=0
  if [ -f "$out" ]; then lines=$(wc -l < "$out"); fi
  missing2=$(python3 scripts/count_missing.py "$fcases" "$out")
  echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) alpha14 shard=$idx rc=$rc lines=$lines missing=$missing2 wall_s=$((t1-t0)) budget_s=$BUDGET" >> logs/run_alpha14.log
  echo "alpha14 shard=$idx rc=$rc lines=$lines missing=$missing2 wall_s=$((t1-t0))"
  if [ "$rc" -eq 124 ]; then echo "timeout on shard $idx (partial progress saved)"; break; fi
  if [ "$rc" -ne 0 ]; then echo "ENGINE ERROR rc=$rc"; exit 1; fi
done
echo ALPHA14_ROUND_DONE
