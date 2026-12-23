#!/usr/bin/env bash
# Resumable single-worker driver for width_lp.py over deterministic row chunks
# of cells/q5_L38/sharp_feasible_q5_L38.txt (the width input).
# Each chunk directory contains sharp_feasible_q5_L38.txt and receives the
# canonical width_lp.py outputs.  A chunk is skipped iff status==0 and outputs
# exist and width_lp_summary.json reports failed==0.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
W="cells/q5_L38/width_chunks"
NCH="${NCH:-$(wc -l < "$W/chunks_manifest.txt" | tr -d ' ')}"
FIRST="${FIRST:-0}"
LAST="${LAST:-$((NCH-1))}"
for c in $(seq "$FIRST" "$LAST"); do
    tag=$(printf '%02d' "$c")
    cd_dir="$W/c$tag"
    feas="$cd_dir/width_feasible_q5_L38.txt"
    cert="$cd_dir/width_farkas_q5_L38.jsonl.gz"
    fail="$cd_dir/width_fail_q5_L38.txt"
    summ="$cd_dir/width_lp_summary.json"
    status="$cd_dir/status"
    log="$cd_dir/width.log"
    if [ -f "$status" ] && [ "$(cat "$status")" = "0" ] && [ -s "$feas" ] && [ -s "$cert" ] && [ -f "$fail" ] && [ -f "$summ" ]; then
        echo "SKIP c$tag $(date -u +%H:%M:%S)"; continue
    fi
    echo "START c$tag $(date -u +%H:%M:%S)"
    rm -f "$feas" "$cert" "$fail" "$summ" "$log.part" "$status"
    if python3 scripts/width_lp.py --cells 5:38 --dir "$cd_dir" --quiet > "$log.part" 2>&1; then
        mv "$log.part" "$log"
        if python3 - "$summ" "$fail" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
v = s['q5_L38']
fail_lines = sum(1 for l in open(sys.argv[2]) if l.strip())
sys.exit(0 if v['failed'] == 0 and fail_lines == 0 else 1)
PY
        then
            echo "0" > "$status"
            echo "DONE c$tag $(date -u +%H:%M:%S)"
        else
            echo "1" > "$status"
            echo "FAIL c$tag (failed rows or summary mismatch) $(date -u +%H:%M:%S)"
            exit 1
        fi
    else
        mv "$log.part" "$log" || true
        echo "FAIL c$tag $(date -u +%H:%M:%S)"
        exit 1
    fi
done
echo "WIDTH_CHUNKS_RANGE_DONE $FIRST..$LAST"
