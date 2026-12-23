#!/usr/bin/env bash
# Single reproduction/verification command for direction D7:
# exclusion of the minimal-depth frontier cell (q,|L|)=(7,42).
#
# Usage (from the repository root or anywhere):
#   bash research/topheavy-beyond-9/D7/run_all.sh           # full audit + verifier (~8 min)
#   bash research/topheavy-beyond-9/D7/run_all.sh --deep    # also re-run third enumerator indep_enum_m7
#   bash research/topheavy-beyond-9/D7/run_all.sh --full    # also re-run all 198 search shards
#
# Everything is exact integer arithmetic in C++ int64/__int128 and Python int.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
mkdir -p "$HERE/logs"
python3 "$HERE/src/verify_all.py" "$@" | tee "$HERE/logs/VERIFY.out"
python3 "$HERE/src/make_sha.py"
( cd "$HERE" && sha256sum -c SHA256SUMS --quiet )
echo "ALL D7 (q=7,|L|=42) CHECKS PASSED"
