#!/usr/bin/env bash
# Single reproduction command for the q=4 minimal-depth frontier cells
# |L| = 4..28 (exact enumeration, Hilbert-Macaulay LP Farkas certificates,
# sharpened-window LP Farkas certificates, exact level-freezing search).
#
# Usage:
#   bash .ultramath/smxy17cya/m2/run_all.sh            # full reproduce (~70 min, 2 threads)
#   bash .ultramath/smxy17cya/m2/run_all.sh --verify-only
#   bash .ultramath/smxy17cya/m2/run_all.sh --layers 21 22
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
if [[ "${1:-}" == "--verify-only" ]]; then
  exec python3 tools/verify_saved.py
fi
if [[ "${1:-}" == "--layers" ]]; then
  shift
  LAYERS=("$@")
else
  LAYERS=($(seq 4 29))
fi
mkdir -p cells data
for L in "${LAYERS[@]}"; do
  C="cells/q4_L${L}"
  mkdir -p "$C"
  echo "=== [$(date +%H:%M:%S)] q=4 L=${L}"
  python3 tools/enum_signatures.py 4 "$L" "$C/sigs_q4_L${L}.txt" | tee "$C/enum.out"
  if [[ "$L" -lt 13 ]]; then
    : > "$C/sigs_q4_L${L}.txt"
    continue
  fi
  python3 tools/gen_farkas.py "$C/sigs_q4_L${L}.txt" 4 "$C/farkas_q4_L${L}.jsonl.gz" "$C/survkeys_q4_L${L}.jsonl" > "$C/gen_farkas.log" 2>&1
  tail -1 "$C/gen_farkas.log"
  python3 tools/verify_farkas.py "$C/farkas_q4_L${L}.jsonl.gz" > "$C/verify_farkas.out" 2>&1
  tail -1 "$C/verify_farkas.out"
  python3 tools/filter_surv.py 4 "$C/sigs_q4_L${L}.txt" "$C/survkeys_q4_L${L}.jsonl" "$C/sigs_q4_L${L}_lp_surv.txt" | tee "$C/filter_surv.out"
  python3 tools/sharp_filter_cell.py 4 "$C/sigs_q4_L${L}_lp_surv.txt" "q4_L${L}" > "$C/sharp_filter.log" 2>&1
  tail -1 "$C/sharp_filter.log"
  cp "data/q4_L${L}_sharp_farkas.jsonl.gz" "data/sharp_farkas_q4_L${L}.jsonl.gz"
  if [[ -s "$C/sigs_q4_L${L}_lp_surv.txt" ]]; then
    python3 tools/verify_sharp_m1.py "data/sharp_farkas_q4_L${L}.jsonl.gz" > "$C/verify_sharp.out" 2>&1
    cat "$C/verify_sharp.out"
  fi
  if [[ "$L" -eq 29 ]]; then
    python3 tools/width_lp_q4.py --cells 4:29 > "$C/width_lp.log" 2>&1
    tail -1 "$C/width_lp.log"
    cp "data/q4_L29_width_farkas.jsonl.gz" "data/width_farkas_q4_L29.jsonl.gz"
    python3 tools/verify_sharp_m1.py "data/width_farkas_q4_L29.jsonl.gz" > "$C/verify_width.out" 2>&1
    cat "$C/verify_width.out"
    ./tools/indep_search 4 "data/q4_L29_width_feasible.txt" | tee "$C/search.out"
  else
    ./tools/indep_search 4 "data/q4_L${L}_sharp_feasible.txt" | tee "$C/search.out"
  fi
done
python3 tools/verify_saved.py
