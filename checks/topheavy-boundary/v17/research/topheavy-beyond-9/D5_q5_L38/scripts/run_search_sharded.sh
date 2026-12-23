#!/usr/bin/env bash
# Deterministic single-worker chunked exact search driver for cell
# (q,|L|)=(5,38).  Chunks live in cells/q5_L38/search_chunks/chunk_XXX.txt;
# a chunk is skipped iff its output already ends with a DONE line.
# Atomic output via .tmp.$$ + mv.  MAX_SECONDS (default 0=unlimited) stops
# launching new chunks after the elapsed time; the running chunk finishes.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
export OMP_NUM_THREADS=1
CH="$ROOT/cells/q5_L38/search_chunks"
MAX_SECONDS="${MAX_SECONDS:-0}"
FIRST="${FIRST:-0}"
NCH="${NCH:-$(wc -l < "$CH/chunks_manifest.txt" | tr -d ' ')}"
LAST="${LAST:-$((NCH-1))}"
START="$(date +%s)"
for ((i=FIRST; i<=LAST; i++)); do
    tag=$(printf '%03d' "$i")
    chunk="$CH/chunk_${tag}.txt"
    out="$CH/chunk_${tag}.out"
    if [ -f "$out" ] && grep -q '^DONE ' "$out"; then
        echo "SKIP chunk $tag $(date -u +%H:%M:%S)"
        continue
    fi
    if [ "$MAX_SECONDS" -gt 0 ]; then
        now="$(date +%s)"
        if [ $((now - START)) -ge "$MAX_SECONDS" ]; then
            echo "TIME_LIMIT_REACHED after $((now-START))s, not launching chunk $i"
            break
        fi
    fi
    echo "START chunk $tag $(date -u +%H:%M:%S)"
    tmp="$CH/chunk_${tag}.out.tmp.$$"
    ./scripts/search_v7 5 "$chunk" > "$tmp"
    mv "$tmp" "$out"
    echo "FINISH chunk $tag $(date -u +%H:%M:%S)"
done
ndone=0
for ((i=0; i<NCH; i++)); do
    tag=$(printf '%03d' "$i")
    if [ -f "$CH/chunk_${tag}.out" ] && grep -q '^DONE ' "$CH/chunk_${tag}.out"; then
        ndone=$((ndone+1))
    fi
done
echo "SEARCH_SHARDED_STATUS done=$ndone of $NCH"
