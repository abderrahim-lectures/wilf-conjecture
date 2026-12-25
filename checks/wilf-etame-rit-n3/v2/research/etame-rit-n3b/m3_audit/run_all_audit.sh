#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo '=== [1] SHA-256 verification of coordinator report key files ==='
python3 audit_hashes.py
echo '=== [2] Core analytic audit (sympy identities, books, m2 certificates, random two-corner) ==='
python3 audit_analytic.py
echo '=== [3] Misc checks: degree<=3 counts, X14 borders, X16 example ==='
python3 audit_misc.py
echo '=== [4] Complete independent census size<=20, corner bound m<=17, m=19->20 wall ==='
python3 audit_census.py
echo '=== [5] Independent 4x4x3 and small boxes ==='
python3 audit_box443.py
echo '=== [6] Independent degree<=4 census + RIT_m wall (compile C checker first) ==='
gcc -O3 -std=c17 audit_inj_batch.c -o audit_inj_batch
python3 audit_degree4.py
if [ "${SKIP_M2:-0}" != "1" ]; then
  echo '=== [7] m2 package reproduction audit (restores the two omitted files in a private copy) ==='
  bash audit_m2_restore.sh
fi
echo 'ALL M3 INDEPENDENT AUDIT CHECKS PASSED'
