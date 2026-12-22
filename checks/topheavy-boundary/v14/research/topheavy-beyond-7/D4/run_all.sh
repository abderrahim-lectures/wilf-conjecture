#!/usr/bin/env bash
# Single reproduction command for direction D4: exclusion of (q,|L|)=(7,41).
#
# Usage (from the repository root or anywhere):
#   bash research/topheavy-beyond-7/D4/run_all.sh           # full audit + verifier (~4-6 min)
#   bash research/topheavy-beyond-7/D4/run_all.sh --deep    # also re-run third enumerator indep_enum_m7
#   bash research/topheavy-beyond-7/D4/run_all.sh --full    # also re-run all 136 search shards (~40 min)
#
# Everything is exact integer arithmetic in C++ int64/__int128 and Python int.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
mkdir -p "$HERE/logs"
python3 "$HERE/src/verify_all.py" "$@" | tee "$HERE/logs/VERIFY.out"
python3 "$HERE/src/make_sha.py"
( cd "$HERE" && sha256sum -c SHA256SUMS --quiet )
echo "ALL D4 (q=7,|L|=41) CHECKS PASSED"
