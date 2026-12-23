#!/usr/bin/env bash
# Single reproduction/verification command for research/topheavy-beyond-9/D5_q5_L38.
# Default: full exact verification (enumeration recomputation, all certificate
# verifiers, audit, positive controls), then SHA256SUMS regeneration and check.
# --saved-only: skip slow enumeration/control recomputation, still re-verify
# all saved certificates and the exact partition/search audit.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
rm -rf .scratch
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
if [ "${1:-}" = "--saved-only" ]; then
    python3 scripts/verify_all.py --no-controls --no-enum > logs/VERIFY_saved_only.out 2>&1
    tail -25 logs/VERIFY_saved_only.out
else
    python3 scripts/verify_all.py > logs/VERIFY.out 2>&1
    cat logs/VERIFY.out
fi
rm -rf .scratch scripts/__pycache__
python3 scripts/make_manifest.py
sha256sum -c SHA256SUMS --quiet
echo "RUN_ALL_PASSED"
