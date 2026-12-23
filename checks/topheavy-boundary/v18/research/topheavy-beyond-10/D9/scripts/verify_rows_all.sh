#!/usr/bin/env bash
# Run the audited D9 bin/verify_rows 10 on every regenerated shard (280),
# validate each exact output line VERIFY_ROWS PASS q=10 rows=<expected>,
# and save the full log with exact totals/hashes.  Reads only regenerated
# shards in research/topheavy-beyond-10/D9/work/m37/shards_rows_q10_m37.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
BIN="$REPO/research/topheavy-beyond-9/D9/bin/verify_rows"
EXP_SHA=ce7c4463a8c6d2311898a01f4b93aafe3f513a9ad187c09e5bdaaf49aa96e7fc
SH="$HERE/work/m37/shards_rows_q10_m37"
LOG="$HERE/logs/verify_rows_all_shards.log"
[ "$(sha256sum "$BIN" | awk '{print $1}')" = "$EXP_SHA" ] || { echo "verify_rows SHA mismatch" >&2; exit 1; }
[ -f "$SH/SHA256SUMS" ] || { echo "missing regenerated shards" >&2; exit 1; }
t0=$(date +%s)
{
  echo "VERIFY_ROWS_ALL_BEGIN q=10 shards=280 bin_sha=$EXP_SHA"
  total=0
  for i in $(seq 0 279); do
    name=$(printf 's_%04d.txt' "$i")
    if [ "$i" -lt 279 ]; then exp=500000; else exp=161324; fi
    out=$("$BIN" 10 "$SH/$name")
    if [ "$out" != "VERIFY_ROWS PASS q=10 rows=$exp" ]; then
      echo "BAD $name: $out (expected VERIFY_ROWS PASS q=10 rows=$exp)" >&2
      exit 1
    fi
    echo "$name $out"
    total=$((total+exp))
  done
  [ "$total" -eq 139661324 ] || { echo "bad total $total" >&2; exit 1; }
  echo "VERIFY_ROWS_ALL_PASS q=10 rows=$total shards=280"
} | tee "$LOG"
t1=$(date +%s)
echo "wall_s=$((t1-t0)) log_sha=$(sha256sum "$LOG" | awk '{print $1}')"
