#!/usr/bin/env bash
# Deterministic chunked exact search worker for cell (q,|L|)=(5,39).
# Chunks live in cells/q5_L39/search_chunks/chunk_XXX.txt; a chunk is skipped
# iff its output already ends with a DONE line.  Atomic output via .tmp + mv.
# MAX_SECONDS (default 0=unlimited) stops launching new chunks after the
# elapsed time; the running chunk finishes.
# Worker selects chunk indices i with i % NWORKERS == WORKER_ID in FIRST..LAST.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
export OMP_NUM_THREADS=1
CH="$ROOT/cells/q5_L39/search_chunks"
MAX_SECONDS="${MAX_SECONDS:-0}"
NWORKERS="${NWORKERS:-2}"
WORKER_ID="${WORKER_ID:-0}"
FIRST="${FIRST:-0}"
NCH="${NCH:-$(wc -l < "$CH/chunks_manifest.txt" | tr -d ' ')}"
LAST="${LAST:-$((NCH-1))}"
START="$(date +%s)"
for ((i=FIRST; i<=LAST; i++)); do
    if [ $((i % NWORKERS)) -ne "$WORKER_ID" ]; then
        continue
    fi
    tag=$(printf '%04d' "$i")
    chunk="$CH/chunk_${tag}.txt"
    out="$CH/chunk_${tag}.out"
    if [ -f "$out" ] && grep -q '^DONE ' "$out"; then
        continue
    fi
    if [ "$MAX_SECONDS" -gt 0 ]; then
        now="$(date +%s)"
        if [ $((now - START)) -ge "$MAX_SECONDS" ]; then
            echo "TIME_LIMIT_REACHED worker=$WORKER_ID after $((now-START))s, not launching chunk $i"
            break
        fi
    fi
    echo "START w$WORKER_ID chunk $tag $(date -u +%H:%M:%S)"
    tmp="$CH/chunk_${tag}.out.tmp.$$"
    ./scripts/search_v7 5 "$chunk" > "$tmp"
    mv "$tmp" "$out"
    echo "FINISH w$WORKER_ID chunk $tag $(date -u +%H:%M:%S)"
done
echo "SEARCH_WORKER_DONE worker=$WORKER_ID"
