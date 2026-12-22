#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 src/verify_witnesses.py | tee out/verify_witnesses.out
python3 src/family_check.py | tee out/family_check.out
python3 src/search_extremal.py | tee out/search_extremal.out
echo "ALL CHECKS PASSED"
