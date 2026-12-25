#!/usr/bin/env bash
# Single reproduction command for D3: cell (q,|L|)=(5,39) exact chain audit and
# completed exact search (baseline prior package + exact extension in this dir).
# Default: full exact verification (fresh enumeration recomputation, all saved
# Fraction certificates, all partitions/hashes, live positive controls,
# complete 26,372-chunk search parse).  --saved-only skips enum recompute and
# live controls (still verifies all certificates, partitions and the complete
# search state).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
if [ "${1:-}" = "--saved-only" ]; then
    python3 scripts/verify_d3.py --saved-only 2>&1 | tee logs/VERIFY_saved_only.out
else
    python3 scripts/verify_d3.py 2>&1 | tee logs/VERIFY_full.out
fi
echo "D3_RUN_ALL_PASSED"
