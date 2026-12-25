#!/usr/bin/env bash
# Resumable driver for gen_farkas.py over 16 deterministic key shards of cell
# (q,|L|)=(5,39).  Runs up to WORKERS shards concurrently (each with
# single-threaded BLAS).  A shard is skipped iff its .status file is 0 and
# both canonical outputs exist.  MAX_SECONDS (default 0 = unlimited) stops
# launching new shards after elapsed time; running shards are allowed to
# finish.  Atomic outputs via fixed .part names, so a killed run never leaves
# a canonical partial file.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
cd "$ROOT"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
WORKERS="${WORKERS:-2}"
MAX_SECONDS="${MAX_SECONDS:-0}"
NSH="${NSH:-16}"
CELL="cells/q5_L39"
START="$(date +%s)"

run_shard() {
    local s="$1"
    local out="$CELL/farkas_q5_L39_s${s}.jsonl.gz"
    local surv="$CELL/survkeys_q5_L39_s${s}.jsonl"
    local status="$CELL/gen_farkas_s${s}.status"
    if [ -f "$status" ] && [ "$(cat "$status")" = "0" ] && [ -s "$out" ] && [ -f "$surv" ]; then
        echo "SKIP s$s $(date -u +%H:%M:%S)"
        return 0
    fi
    echo "START s$s $(date -u +%H:%M:%S)"
    local log="$CELL/gen_farkas_s${s}.log"
    local tmpout="${out}.part"
    local tmpsurv="${surv}.part"
    local tmplog="${log}.part"
    rm -f "$tmpout" "$tmpsurv" "$tmplog" "$status"
    if python3 scripts/gen_farkas.py "$CELL/keyshard_q5_L39_${s}.txt" 5 "$tmpout" "$tmpsurv" > "$tmplog" 2>&1; then
        mv "$tmpout" "$out"
        mv "$tmpsurv" "$surv"
        mv "$tmplog" "$log"
        echo "0" > "$status"
        echo "DONE s$s $(date -u +%H:%M:%S)"
    else
        mv "$tmplog" "$log" || true
        rm -f "$tmpout" "$tmpsurv"
        echo "FAIL s$s $(date -u +%H:%M:%S)"
        return 1
    fi
}

pids=()
for s in $(seq 0 $((NSH - 1))); do
    if [ "$MAX_SECONDS" -gt 0 ]; then
        now="$(date +%s)"
        if [ $((now - START)) -ge "$MAX_SECONDS" ]; then
            echo "TIME_LIMIT_REACHED after $((now - START))s, not launching s$s"
            break
        fi
    fi
    while [ "$(jobs -rp | wc -l)" -ge "$WORKERS" ]; do
        sleep 2
    done
    run_shard "$s" &
    pids+=("$!")
done
fail=0
for p in "${pids[@]:-}"; do
    if ! wait "$p"; then fail=1; fi
done
if [ "$fail" -ne 0 ]; then
    echo "GEN_FARKAS_SHARDED_FAILED" >&2
    exit 1
fi
ndone=0
for s in $(seq 0 $((NSH - 1))); do
    if [ -f "$CELL/gen_farkas_s${s}.status" ] && [ "$(cat "$CELL/gen_farkas_s${s}.status")" = "0" ]; then
        ndone=$((ndone + 1))
    fi
done
echo "GEN_FARKAS_SHARDED_STATUS done=$ndone of $NSH"
if [ "$ndone" -eq "$NSH" ]; then
    echo "GEN_FARKAS_SHARDED_DONE"
else
    echo "GEN_FARKAS_SHARDED_PARTIAL"
    exit 2
fi
