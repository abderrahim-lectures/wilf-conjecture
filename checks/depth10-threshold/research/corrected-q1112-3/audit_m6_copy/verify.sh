#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "=== q456 exact duals ==="
python3 scripts/verify_q456_certs.py
echo "=== q789 partial exact duals ==="
python3 scripts/verify_partial_7_12.py
echo "=== Family A witnesses (q=4,5,6; n<=4) ==="
python3 work/verify_familyA.py 4
echo "=== counterexample search ==="
python3 scripts/search_counterexamples.py
echo "=== exact Farey table verification q=10..30 ==="
python3 scripts/verify_h_farey.py 30
echo "ALL M6 DIRECTION-D3 CHECKS PASSED"
