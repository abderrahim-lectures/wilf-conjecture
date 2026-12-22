#!/usr/bin/env bash
# Single reproduction / verification command for direction D3:
# exact exclusion of the frontier cell (q,|L|)=(5,37).
#
# Run from the repo root:
#   bash research/topheavy-beyond-7/D3_q5_L37/run_all.sh
#   bash research/topheavy-beyond-7/D3_q5_L37/run_all.sh --deep-unpruned
#   bash research/topheavy-beyond-7/D3_q5_L37/run_all.sh --no-controls
#
# Default (~1-2 min): recomputes the L=37 enumeration from C++ source and checks
# its SHA (also L=36/L=35 accepted SHAs and C++ vs Python L=25), re-verifies
# all 130,963 LP + 14,893 sharp + 5,389 width exact Fraction certificates,
# re-runs the exact partition/search-total audit, and runs the unpruned-vs-v7
# positive controls plus the saved actual-L=37 50-row sample check.
# --deep-unpruned additionally recomputes the 50-row unpruned actual-L=37
# control (5,880,635,314 nodes, ~46 min wall in the saved run).
# Exact integer/Fraction arithmetic only.  Regenerates SHA256SUMS after
# verification so it includes logs/VERIFY.out, then checks the manifest.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
python3 scripts/verify_all.py "$@" | tee logs/VERIFY.out
python3 scripts/make_manifest.py
sha256sum -c SHA256SUMS --quiet
echo "D3_Q5_L37_ALL_CHECKS_PASSED"
