#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_counterexample_q2.py
python3 verify_equal_typeI.py
echo "MASTER CHECK PASSED"
