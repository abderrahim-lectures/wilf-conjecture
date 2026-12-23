#!/usr/bin/env bash
# Resumable single-worker completion of the sharp stage for chunks c06,c07
# (D2_q5_L38 left these incomplete).  Four deterministic subchunks per chunk.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
D="cells/q5_L38/sharp_chunks"
for tag in c06a c06b c06c c06d c07a c07b c07c c07d; do
    feas="$D/q5_L38_${tag}_sharp_feasible.txt"
    cert="$D/q5_L38_${tag}_sharp_farkas.jsonl.gz"
    status="$D/sharp_${tag}.status"
    log="$D/sharp_${tag}.log"
    if [ -f "$status" ] && [ "$(cat "$status")" = "0" ] && [ -s "$feas" ] && [ -s "$cert" ]; then
        echo "SKIP $tag $(date -u +%H:%M:%S)"; continue
    fi
    echo "START $tag $(date -u +%H:%M:%S)"
    rm -f "$feas" "$cert" "$log.part" "$status"
    if python3 scripts/sharp_filter_cell.py 5 "$D/sub/chunk_${tag}.txt" "q5_L38_${tag}" > "$log.part" 2>&1; then
        mv "$log.part" "$log"
        echo "0" > "$status"
        echo "DONE $tag $(date -u +%H:%M:%S)"
    else
        mv "$log.part" "$log" || true
        echo "FAIL $tag $(date -u +%H:%M:%S)"; exit 1
    fi
done
echo SHARP_C06_C07_DONE
