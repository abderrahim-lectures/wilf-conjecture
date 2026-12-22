#!/bin/bash
# Single reproduction command for the m8 TARGET B contribution.
# Requires: python3 (exact integers/booleans only) and cadical on PATH
# (in the project VM: /opt/lean/bin/cadical).
set -euo pipefail
cd "$(dirname "$0")"
python3 p_q1_signature.py | tee p_q1_signature.out
python3 verify_boundary.py | tee verify_boundary.out
python3 verify_extensions.py 33 34 35 | tee verify_extensions.out
echo "ALL M8 BOUNDARY CHECKS PASSED"
