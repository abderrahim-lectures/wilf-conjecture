#!/usr/bin/env bash
# Resumable single-worker driver for sharp_filter_cell.py over the 8 deterministic
# row chunks of cells/q5_L38/sigs_q5_L38_lp_surv.txt.
# A chunk is skipped iff its status file is 0 and its feasible + cert files exist.
# Any chunk without status=0 is recomputed from scratch (canonical outputs removed).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
D="cells/q5_L38/sharp_chunks"
NCH="${NCH:-8}"
FIRST="${FIRST:-0}"
LAST="${LAST:-$((NCH-1))}"
for c in $(seq "$FIRST" "$LAST"); do
    tag=$(printf '%02d' "$c")
    feas="$D/q5_L38_c${tag}_sharp_feasible.txt"
    cert="$D/q5_L38_c${tag}_sharp_farkas.jsonl.gz"
    status="$D/sharp_c${tag}.status"
    log="$D/sharp_c${tag}.log"
    if [ -f "$status" ] && [ "$(cat "$status")" = "0" ] && [ -s "$feas" ] && [ -s "$cert" ]; then
        echo "SKIP c$tag $(date -u +%H:%M:%S)"; continue
    fi
    echo "START c$tag $(date -u +%H:%M:%S)"
    rm -f "$feas" "$cert" "$log.part" "$status"
    if python3 scripts/sharp_filter_cell.py 5 "$D/chunk_${tag}.txt" "q5_L38_c${tag}" > "$log.part" 2>&1; then
        mv "$log.part" "$log"
        echo "0" > "$status"
        echo "DONE c$tag $(date -u +%H:%M:%S)"
    else
        mv "$log.part" "$log" || true
        echo "FAIL c$tag $(date -u +%H:%M:%S)"
        exit 1
    fi
done
echo "SHARP_CHUNKS_RANGE_DONE $FIRST..$LAST"
