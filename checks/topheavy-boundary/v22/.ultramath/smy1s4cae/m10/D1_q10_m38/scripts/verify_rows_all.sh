#!/usr/bin/env bash
# Exact row verification of all 390 canonical shards by audited verify_rows.
set -euo pipefail
D="$(cd "$(dirname "$0")/.." && pwd)"
SH="$D/work/m38/shards_rows_q10_m38"
OUT="$D/logs/verify_rows_all390.log"
: > "$OUT"
ok=0
for i in $(seq 0 389); do
  sf=$(printf "%s/s_%04d.txt" "$SH" "$i")
  if [ "$i" -eq 389 ]; then exp=86675; else exp=500000; fi
  out=$("$D/bin/verify_rows" 10 "$sf")
  echo "$out" >> "$OUT"
  if [ "$out" != "VERIFY_ROWS PASS q=10 rows=$exp" ]; then echo "BAD $sf: $out" >&2; exit 1; fi
  ok=$((ok+1))
  if [ $((ok % 25)) -eq 0 ]; then echo "verified_shards=$ok/390" >&2; fi
done
echo "VERIFY_ROWS_ALL_PASS q=10 shards=390 rows=194586675" >> "$OUT"
