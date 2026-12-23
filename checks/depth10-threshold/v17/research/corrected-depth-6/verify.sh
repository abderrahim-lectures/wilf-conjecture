#!/usr/bin/env bash
# Single reproduction command for research/corrected-depth-6 (published
# packages of Paper 12 v17).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "=== depth 27 full package (4048 residual + 51 boundary profiles) ==="
(cd depth27_full && python3 verify_depth27_par.py)

echo "=== depth 28 boundary (53 profiles, 212 coarse-cell records) ==="
(cd depth28_boundary && bash run_all.sh)

echo "=== corrected m7 Farey exception certificates: 41 profiles closed, 72 remain ==="
python3 farey_m7/verify_m7_extra.py

echo "=== complete Boolean truncation-defect classification (n>=5, all q>=4) ==="
(cd boolean && python3 verify_boolean_classification.py)

echo "=== m5 q=4 n=4 profile (3,1,0): open window m>=51,rho<=7 closed ==="
(cd support_m5_q4/q4_prof31_window && bash verify.sh)

echo "=== m6 q=9 profile (1,2,0^6): all-m min W0 = -1 ==="
(cd support_m6_q9 && bash run_all.sh)

echo "=== m8 depth-3 support-{1,2} minima n=4,5,6 and cellwise n=4 duals ==="
(cd support_m8_q3 && bash run_all.sh)

echo "ALL CORRECTED-DEPTH-6 PUBLISHED CHECKS PASSED"
