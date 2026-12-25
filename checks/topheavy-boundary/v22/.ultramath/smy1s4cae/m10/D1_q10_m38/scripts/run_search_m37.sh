#!/usr/bin/env bash
# Resumable deterministic single-threaded shard search for (q,m)=(10,37).
# Reuses the audited fast_search binary (mode 1, exact integer arithmetic,
# no node cap) from the accepted D6 toolchain.  Row shards are read in place
# from the read-only prior package research/topheavy-beyond-8/D10_m37_q10
# (never copied, never modified); logs are written only in this D9 package.
# Completed logs s_XXXX.out are validated and skipped; partial .tmp ignored.
# BUDGET (seconds, default 3000) stops cleanly before starting a new shard
# once elapsed >= BUDGET.  MAX_SHARDS optionally limits shards started.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
Q=10; M=37
PRIOR="${PRIOR:-$HERE/../../topheavy-beyond-8/D10_m37_q10}"
SH="${SHARD_DIR:-$PRIOR/work/m37/shards_rows_q10_m37}"
OUT="$HERE/work/m37/logs_rows_q10_m37"
THR="${OMP_NUM_THREADS:-1}"
BUDGET="${BUDGET:-3000}"
MAX_SHARDS="${MAX_SHARDS:-0}"
mkdir -p "$OUT"
if [ ! -f "$SH/.gen_done" ]; then echo "missing $SH/.gen_done (prior row shards required)" >&2; exit 1; fi
shopt -s nullglob
shards=( "$SH"/s_*.txt )
shopt -u nullglob
n=${#shards[@]}
if [ "$n" -ne 280 ]; then echo "expected 280 shards, got $n" >&2; exit 1; fi
val_log() {
  python3 - "$1" "$Q" "$2" <<'PY'
import re,sys
p,q,nl=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
lines=[l.rstrip('\n') for l in open(p)]
if len(lines)!=1: sys.exit(1)
d=lines[0]
m=re.match(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$',d)
if not m: sys.exit(1)
v=list(map(int,m.groups()[:6]))
if v[0]!=q or v[1]!=nl or v[2]<0 or v[3]!=0 or v[4]!=0 or v[5]!=0: sys.exit(1)
PY
}
started=0; completed_before=0; completed_now=0; skipped=0
t_all0=$(date +%s)
echo "RUN_START epoch=$t_all0 budget=$BUDGET max_shards=$MAX_SHARDS thr=$THR"
for f in "${shards[@]}"; do
  bn="$(basename "$f" .txt)"
  log="$OUT/${bn}.out"
  nlines="$(wc -l < "$f")"
  if [ -f "$log" ] && val_log "$log" "$nlines"; then
    completed_before=$((completed_before+1)); skipped=$((skipped+1)); continue
  fi
  if [ -f "$log" ]; then echo "INVALID existing log $log (refusing to overwrite silently)" >&2; exit 2; fi
  if [ "$BUDGET" -gt 0 ] && [ $(( $(date +%s) - t_all0 )) -ge "$BUDGET" ]; then
    echo "BUDGET reached after wall=$(( $(date +%s) - t_all0 ))s; stopping before $bn"
    break
  fi
  if [ "$MAX_SHARDS" -gt 0 ] && [ "$started" -ge "$MAX_SHARDS" ]; then
    echo "MAX_SHARDS=$MAX_SHARDS reached; stopping before $bn"
    break
  fi
  tmp="$OUT/.${bn}.tmp"
  t0=$(date +%s)
  OMP_NUM_THREADS="$THR" "$HERE/bin/fast_search" "$Q" "$f" 1 > "$tmp"
  t1=$(date +%s)
  if ! val_log "$tmp" "$nlines"; then echo "bad output for $bn: $(cat "$tmp")" >&2; exit 3; fi
  mv "$tmp" "$log"
  started=$((started+1)); completed_now=$((completed_now+1))
  echo "shard $bn done wall=$((t1-t0))s $(cat "$log")"
done
total_done=$(ls "$OUT"/s_*.out 2>/dev/null | wc -l)
t_all1=$(date +%s)
echo "SEARCH_PROGRESS completed=$total_done/$n newly_completed=$completed_now skipped_existing=$skipped started=$started elapsed=$((t_all1-t_all0))s"
echo "RUN_END epoch=$t_all1 elapsed=$((t_all1-t_all0))s"
