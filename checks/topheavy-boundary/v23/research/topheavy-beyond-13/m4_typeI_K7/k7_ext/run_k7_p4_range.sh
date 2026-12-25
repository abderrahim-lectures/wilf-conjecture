#!/usr/bin/env bash
# Exact K=7 four-signature near-miss search over a p4 range, 2 workers on disjoint records.
# Usage: run_k7_p4_range.sh PS_LO PS_HI [PER_P4_TIMEOUT]
set -uo pipefail
cd "$(dirname "$0")"
PLO=${1:-6}; PHI=${2:-20}; TMO=${3:-420}
mkdir -p outputs logs
log=logs/p4_range_run.log
for ps in $(seq "$PLO" "$PHI"); do
  ok=1
  for w in A B; do
    f="outputs/p4_${ps}_${w}.out"
    if [ -f "$f" ] && [ "$(grep -c '^RESULT' "$f" || true)" -ge 2 ] && [ "$(grep -c "^  PROG.* p4=${ps} " "outputs/p4_${ps}_${w}.err" 2>/dev/null || true)" -ge 1 ]; then
      :
    else
      ok=0
    fi
  done
  if [ "$ok" = "1" ]; then echo "$(date -u +%FT%TZ) p4=$ps already complete" >> "$log"; continue; fi
  t0=$(date +%s)
  timeout "$TMO" ./bin/search_nearmiss_ext data/k7_p4ge_ext_cases.txt 1 outputs/p4_${ps}_A.out 0 2 "$ps" "$ps" > outputs/p4_${ps}_A.stdout 2> outputs/p4_${ps}_A.err &
  P1=$!
  timeout "$TMO" ./bin/search_nearmiss_ext data/k7_p4ge_ext_cases.txt 1 outputs/p4_${ps}_B.out 2 4 "$ps" "$ps" > outputs/p4_${ps}_B.stdout 2> outputs/p4_${ps}_B.err &
  P2=$!
  wait $P1; r1=$?
  wait $P2; r2=$?
  t1=$(date +%s)
  na=$(grep -c "^  PROG.* p4=${ps} " outputs/p4_${ps}_A.err 2>/dev/null || true)
  nb=$(grep -c "^  PROG.* p4=${ps} " outputs/p4_${ps}_B.err 2>/dev/null || true)
  ra=$(grep -c '^RESULT' outputs/p4_${ps}_A.out 2>/dev/null || true)
  rb=$(grep -c '^RESULT' outputs/p4_${ps}_B.out 2>/dev/null || true)
  echo "$(date -u +%FT%TZ) p4=$ps rcA=$r1 rcB=$r2 progA=$na progB=$nb resA=$ra resB=$rb wall_s=$((t1-t0))" >> "$log"
  echo "p4=$ps rcA=$r1 rcB=$r2 progA=$na progB=$nb resA=$ra resB=$rb wall_s=$((t1-t0))"
  if [ "$r1" != "0" ] || [ "$r2" != "0" ]; then echo "STOP_INCOMPLETE_P4 $ps"; exit 0; fi
done
echo K7_P4_RANGE_DONE_$PLO_$PHI
