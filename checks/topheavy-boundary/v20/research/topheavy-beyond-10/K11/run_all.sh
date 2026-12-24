#!/bin/bash
# K=11 forced-both + nonforced complete exact verification / reproduction.
#   bash run_all.sh --saved-only   # exact verifiers + manifest + saved controls (~30 s)
#   bash run_all.sh --full         # also reruns brute K11 and sample rerun controls (~2 min)
# Every assertion is exact integer / SHA-256; no floating point.
set -euo pipefail
cd "$(dirname "$0")"
MODE=${1:---saved-only}
mkdir -p logs work
if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS > logs/sha256_check.log
fi
python3 scripts/verify_k11_forced.py --require-complete --write-cert > logs/verify_k11_forced.stdout
grep -q K11_FORCED_COMPLETE logs/verify_k11_forced.stdout
python3 scripts/verify_k11_nonforced.py --shards 32 --require-complete --write-cert > logs/verify_k11_nonforced.stdout
grep -q K11_NONFORCED_COMPLETE logs/verify_k11_nonforced.stdout
python3 scripts/verify_d10_k11_equiv.py > logs/verify_d10_k11_equiv.log 2>&1
grep -q K11_VERIFY_PASSED logs/verify_d10_k11_equiv.log
python3 scripts/verify_d10_k12_equiv.py > logs/verify_d10_k12_equiv.log 2>&1
grep -q K12_VERIFY_PASSED logs/verify_d10_k12_equiv.log
grep -q K11_FORCED_CONTROLS_PASSED logs/controls.log
grep -q K11_NONFORCED_CONTROLS_PASSED logs/nonforced_controls.log
if [ "$MODE" = "--full" ]; then
  python3 scripts/run_controls.py
  python3 scripts/run_nonforced_controls.py
  if [ -f SHA256SUMS ]; then
    sha256sum -c SHA256SUMS > logs/sha256_check_after_controls.log
  fi
fi
echo K11_RUN_ALL_PASSED
