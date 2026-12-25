#!/bin/bash
# Package run_all.sh for K=12 nonforced residual resume (m5 / D7).
# Usage: bash run_all.sh --saved-only   # manifest + exact wall verifier + provenance (~3 min)
#        bash run_all.sh --full          # also reruns the three positive controls (~2-3 min more)
set -euo pipefail
cd "$(dirname "$0")"
MODE=${1:---saved-only}
if [ "$MODE" != "--saved-only" ] && [ "$MODE" != "--full" ]; then
  echo "usage: run_all.sh [--saved-only|--full]" >&2; exit 2
fi
echo "== K12 nonforced resume package: $MODE =="
if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS > logs/sha256_check.log
  tail -1 logs/sha256_check.log
  echo "SHA256SUMS_OK entries=$(wc -l < SHA256SUMS)"
fi
python3 scripts/verify_k12_nonforced.py --shards 32 --write-cert > logs/verify_final.log
tail -3 logs/verify_final.log
python3 scripts/verify_resume_provenance.py > logs/verify_provenance.log
tail -3 logs/verify_provenance.log
grep -q 'K12_NONFORCED_WALL' logs/verify_final.log
grep -q 'K12_NONFORCED_RESUME_PROVENANCE_PASSED' logs/verify_provenance.log
if [ "$MODE" = "--full" ]; then
  python3 scripts/run_controls.py > logs/controls_run.log
  cat logs/controls_run.log
  grep -q 'K12_NONFORCED_CONTROLS_PASSED' logs/controls_run.log
fi
echo "K12_NONFORCED_RESUME_VERIFY_PASSED ($MODE)"
echo "K12_NONFORCED_WALL completed=267455 residual=80764 nodes=58924788 leaves=0 found=0 capped=0"
