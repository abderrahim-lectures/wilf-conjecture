#!/usr/bin/env bash
# Slow full reproduction: re-runs all full-alpha 3D CAD computations
# (teeth of the exception-resolution proofs) and re-checks every record.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/verify_full_cad_rerun.py
python3 scripts/aggregate_summary.py > /dev/null
python3 scripts/resolved_exceptions.py
python3 scripts/verify_full_cad_records.py
echo "ALL FULL-ALPHA CAD RERUNS AND ACCOUNTING PASSED"
