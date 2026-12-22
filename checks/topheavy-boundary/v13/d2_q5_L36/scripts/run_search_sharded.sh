#!/usr/bin/env bash
# Deterministic chunked exact search driver for cell (q,|L|)=(5,36).
# Requires cells/q5_L36/search_chunks/chunk_XX.txt (12 contiguous chunks)
# and scripts/search_v7 compiled from scripts/search_v7.cpp.
# Chunks are independent; a chunk is skipped iff its output has a DONE line.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
CH="$ROOT/cells/q5_L36/search_chunks"
WORKERS="${WORKERS:-2}"
mkdir -p "$CH"
run_one() {
    local i="$1"
    local tag
    tag=$(printf '%02d' "$i")
    local chunk="$CH/chunk_${tag}.txt"
    local out="$CH/chunk_${tag}.out"
    if [ -f "$out" ] && grep -q '^DONE ' "$out"; then
        echo "SKIP chunk $tag"
        return 0
    fi
    echo "START chunk $tag $(date -u +%H:%M:%S)"
    local tmp="$CH/chunk_${tag}.out.tmp"
    OMP_NUM_THREADS=1 ./scripts/search_v7 5 "$chunk" > "$tmp"
    mv "$tmp" "$out"
    echo "FINISH chunk $tag $(date -u +%H:%M:%S)"
}
pids=()
for i in $(seq 0 11); do
    while [ "$(jobs -rp | wc -l)" -ge "$WORKERS" ]; do
        sleep 1
    done
    run_one "$i" &
    pids+=("$!")
done
fail=0
for p in "${pids[@]}"; do
    if ! wait "$p"; then fail=1; fi
done
if [ "$fail" -ne 0 ]; then
    echo "SEARCH_SHARDED_FAILED" >&2
    exit 1
fi
for i in $(seq 0 11); do
    tag=$(printf '%02d' "$i")
    grep -q '^DONE ' "$CH/chunk_${tag}.out" || { echo "missing DONE $tag" >&2; exit 1; }
done
echo "SEARCH_SHARDED_DONE"
