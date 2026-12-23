#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/verify_level_lemma.py
python3 scripts/verify_cellwise_n4.py
python3 scripts/verify_q3_n4.py
python3 scripts/verify_q3_n5.py
python3 scripts/verify_q3_n6.py
python3 scripts/verify_extra_observations.py
echo "ALL SUPPORT-Q3 N4/N5/N6 AND CELLWISE N4 VERIFICATIONS PASSED"
