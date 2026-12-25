#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c <<'SUMS'
8762fda6b02fe808c487ae91209c642e4fa8e23c3eaaf5c74793aefc440cc060  data/residual_candidates_82.txt
0f948dc4624774dfa351f31f964372d3bbe38216c2a0997baa58592910272eb7  scripts/ref_verify_n16.py
SUMS
( cd ../../../research/topheavy-beyond-12/D_typeI_n16 && ./bin/verify_n16 . | tee "$OLDPWD/logs/verify_n16_rerun.out" | tail -4 )
grep -q "VERIFY_N16 PASSED" logs/verify_n16_rerun.out
python3 scripts/verify_shave82.py | tee logs/verify_shave82.out
grep -q "VERIFY_SHAVE82 PASSED" logs/verify_shave82.out
python3 scripts/poscontrol_shave.py | tee logs/poscontrol_shave.out
grep -q "failures=0" logs/poscontrol_shave.out
echo "STAGE1_TYPEI_PASSED"
