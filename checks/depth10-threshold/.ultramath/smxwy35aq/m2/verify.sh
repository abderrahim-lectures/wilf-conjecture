#!/bin/sh
# Single reproduction command for m2/d3: exact verification of the
# support-{1,2}, p_2>=1 W_0<0 counterexamples and the q=7 family.
set -e
cd "$(dirname "$0")"
python3 src/verify_all.py
python3 src/verify_family.py
echo "verify.sh: ALL CHECKS PASSED"
