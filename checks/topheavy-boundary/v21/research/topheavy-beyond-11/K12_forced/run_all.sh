#!/bin/bash
# K=12 forced-both exact search: saved-state verification / controls.
#   bash run_all.sh --saved-only   # exact verifier + data audit + manifest check (~10 s)
#   bash run_all.sh --full         # also reruns K11/K12 positive controls (~40 s)
# Every assertion is exact integer / SHA-256; no floating point.
set -euo pipefail
cd "$(dirname "$0")"
MODE=${1:---saved-only}
mkdir -p logs work
if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS > logs/sha256_check.log
fi
python3 scripts/verify_k12_forced.py --write-cert > logs/verify_k12_forced.stdout
grep -Eq 'K12_FORCED_(COMPLETE|WALL)' logs/verify_k12_forced.stdout
python3 scripts/verify_d10_k12_equiv.py > logs/verify_d10_k12_equiv.log 2>&1
grep -q K12_VERIFY_PASSED logs/verify_d10_k12_equiv.log
python3 scripts/make_cases.py > logs/make_cases_recheck.log 2>&1
grep -q MAKE_K12_CASES_OK logs/make_cases_recheck.log
grep -q K12_FORCED_CONTROLS_PASSED logs/controls.log
if [ "$MODE" = "--full" ]; then
  python3 scripts/run_controls.py > logs/controls.stdout 2>&1
  grep -q K12_FORCED_CONTROLS_PASSED logs/controls.stdout
  if [ -f SHA256SUMS ]; then
    sha256sum -c SHA256SUMS > logs/sha256_check_after_controls.log
  fi
fi
echo K12_RUN_ALL_PASSED
