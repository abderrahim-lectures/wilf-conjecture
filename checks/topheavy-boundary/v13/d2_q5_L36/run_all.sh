#!/usr/bin/env bash
# Single reproduction / verification command for direction D2 (board id d5):
# exact exclusion of the frontier cell (q,|L|)=(5,36).
#
# Usage:
#   bash research/topheavy-beyond-6/d2_q5_L36/run_all.sh          # audit+verify ~4-5 min
#   bash research/topheavy-beyond-6/d2_q5_L36/run_all.sh --deep   # + 50-row unpruned L36 control (~66 s more)
#   bash research/topheavy-beyond-6/d2_q5_L36/run_all.sh --no-controls
#
# Exact integer/Fraction arithmetic only.  Regenerates SHA256SUMS after
# verification so it includes logs/VERIFY.out, then checks the manifest.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
python3 scripts/verify_all.py "$@" | tee logs/VERIFY.out
python3 scripts/make_manifest.py
sha256sum -c SHA256SUMS --quiet
echo "D2_Q5_L36_ALL_CHECKS_PASSED"
