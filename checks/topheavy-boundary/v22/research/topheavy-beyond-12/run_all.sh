#!/usr/bin/env bash
# Single reproduction / verification command for results/topheavy-beyond-12.md.
#
#   bash research/topheavy-beyond-12/run_all.sh --saved-only
#       Verifies every saved package and recovered wall in research/topheavy-beyond-12/
#       and the recovered previous-swarm packages under .ultramath/smy1s4cae/.
#       Includes the full m7 (6,42) exact check (~4-6 min), so total ~8-12 min.
#   bash research/topheavy-beyond-12/run_all.sh --saved-only --no-m7
#       Skips the long m7 re-verification (still runs all five in-package verifiers
#       and the recovered compact verifier; ~3-4 min).
#   bash research/topheavy-beyond-12/run_all.sh --saved-only --no-hash-rows
#       Also skips hashing the multi-GB row shards in recovered/verify_recovered.py
#       (faster, uses saved meta/verify_rows logs; exact search logs still checked).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
MODE="${1:---saved-only}"
shift || true
NO_M7=0; NO_HASH=0
for a in "$@"; do
  case "$a" in
    --no-m7) NO_M7=1 ;;
    --no-hash-rows) NO_HASH=1 ;;
    *) echo "unknown option $a" >&2; exit 2 ;;
  esac
done
case "$MODE" in
  --saved-only) ;;
  *) echo "usage: bash run_all.sh [--saved-only] [--no-m7] [--no-hash-rows]" >&2; exit 2 ;;
esac
export PYTHONDONTWRITEBYTECODE=1

echo "== 1. D_general_topheavy (m4): exact audit =="
( cd "$HERE/D_general_topheavy" && bash run_all.sh --saved-only ) | tail -2

echo "== 2. D_m6_K7_K13 (m6): K=7 p4=6..25 wall + K=13 stream/reduction/partial walls =="
( cd "$HERE/D_m6_K7_K13" && bash run_all.sh ) | tail -4

echo "== 3. D_q4_L40: reduction chain + exact partial search wall (3303/3343 rows) =="
( cd "$HERE/D_q4_L40" && bash run_all.sh --saved-only ) | tail -8

echo "== 4. D_typeI_n16 (m9): complete n=16 screen + obstruction partition + 82 residual rows =="
( cd "$HERE/D_typeI_n16" && bash run_all.sh ) | tail -4

echo "== 5. K12_nonforced_resume (m5): updated exact search wall 267455/348219 =="
( cd "$HERE/K12_nonforced_resume" && bash run_all.sh --saved-only ) | tail -6

echo "== 6. Recovered member packages from swarm smy1s4cae =="
if [ "$NO_HASH" = "1" ]; then
  python3 "$HERE/recovered/verify_recovered.py" --no-hash-rows
else
  python3 "$HERE/recovered/verify_recovered.py"
fi

if [ "$NO_M7" = "0" ]; then
  echo "== 7. Recovered m7 (q=6,|L|=42) full saved exact verification =="
  ( cd "$REPO/.ultramath/smy1s4cae/m7" && bash run_all.sh --saved-only ) > "$HERE/recovered/m7_saved_verify.log"
  grep -q 'D6_Q6_L42_ALL_CHECKS_PASSED' "$HERE/recovered/m7_saved_verify.log"
  tail -8 "$HERE/recovered/m7_saved_verify.log"
fi

echo "BEYOND12_RUN_ALL_PASSED"
