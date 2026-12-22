#!/usr/bin/env bash
# Deterministic chunked exact search driver for cell (q,|L|)=(5,37).
# Chunks live in cells/q5_L37/search_chunks/chunk_XX.txt; a chunk is skipped
# iff its output file already has a DONE line.  Atomic output via .tmp+mv.
# WORKERS defaults to 2; MAX_SECONDS (default 0 = unlimited) stops launching
# new chunks after the given elapsed time and waits for running ones.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
CH="$ROOT/cells/q5_L37/search_chunks"
WORKERS="${WORKERS:-2}"
MAX_SECONDS="${MAX_SECONDS:-0}"
NCH="$(wc -l < "$CH/chunks_manifest.txt" | tr -d ' ')"
START="$(date +%s)"
run_one() {
    local i="$1"
    local tag
    tag=$(printf '%02d' "$i")
    local chunk="$CH/chunk_${tag}.txt"
    local out="$CH/chunk_${tag}.out"
    if [ -f "$out" ] && grep -q '^DONE ' "$out"; then
        echo "SKIP chunk $tag $(date -u +%H:%M:%S)"
        return 0
    fi
    echo "START chunk $tag $(date -u +%H:%M:%S)"
    local tmp="$CH/chunk_${tag}.out.tmp.$$"
    OMP_NUM_THREADS=1 ./scripts/search_v7 5 "$chunk" > "$tmp"
    mv "$tmp" "$out"
    echo "FINISH chunk $tag $(date -u +%H:%M:%S)"
}
pids=()
for ((i=0; i<NCH; i++)); do
    if [ "$MAX_SECONDS" -gt 0 ]; then
        now="$(date +%s)"
        if [ $((now - START)) -ge "$MAX_SECONDS" ]; then
            echo "TIME_LIMIT_REACHED after $((now - START))s, not launching chunk $i"
            break
        fi
    fi
    while [ "$(jobs -rp | wc -l)" -ge "$WORKERS" ]; do
        sleep 1
    done
    run_one "$i" &
    pids+=("$!")
done
fail=0
for p in "${pids[@]:-}"; do
    if ! wait "$p"; then fail=1; fi
done
if [ "$fail" -ne 0 ]; then
    echo "SEARCH_SHARDED_FAILED" >&2
    exit 1
fi
ndone=0
for ((i=0; i<NCH; i++)); do
    tag=$(printf '%02d' "$i")
    if [ -f "$CH/chunk_${tag}.out" ] && grep -q '^DONE ' "$CH/chunk_${tag}.out"; then
        ndone=$((ndone+1))
    fi
done
echo "SEARCH_SHARDED_STATUS done=$ndone of $NCH"
if [ "$ndone" -eq "$NCH" ]; then
    echo "SEARCH_SHARDED_DONE"
else
    echo "SEARCH_SHARDED_PARTIAL"
    exit 2
fi
