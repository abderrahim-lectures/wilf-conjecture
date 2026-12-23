#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_boundary_fast.py --q 28 certs/q28_boundary_fast.jsonl
python3 check_coarse_containment.py --qmin 28 --qmax 28
echo "ALL Q=28 COARSE BOUNDARY CERTIFICATES VERIFIED EXACTLY"
