#!/usr/bin/env bash
# Resumable deterministic shard runner for the exact pruned level-freezing search.
# Usage: run_shards.sh shardsdir logsdir bin q threads [max_new_shards]
set -euo pipefail
shardsdir="$1"; logsdir="$2"; bin="$3"; q="$4"; thr="$5"
maxnew="${6:-1000000}"
mkdir -p "$logsdir"
ran=0
for f in "$shardsdir"/s*; do
  name="$(basename "$f")"
  log="$logsdir/search_${name}.out"
  rows_exp="$(wc -l < "$f")"
  if [ -f "$log" ] && grep -q "^DONE q=$q rows=$rows_exp " "$log"; then
    continue
  fi
  if [ "$ran" -ge "$maxnew" ]; then echo "STOP_MAXNEW ran=$ran"; exit 0; fi
  tmp="$log.tmp.$$"
  OMP_NUM_THREADS="$thr" "$bin" "$q" "$f" > "$tmp"
  mv "$tmp" "$log"
  echo "$name $(tail -n 1 "$log")"
  ran=$((ran+1))
done
echo "ALL_SHARDS_DONE ran=$ran"
