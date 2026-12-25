#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

echo "=== baseline checks ==="
python3 research/etame-matching/verify_baseline.py
echo "=== q=25 value-level wall ==="
python3 research/etame-matching/verify_q25_wall.py
echo "=== q=25 wall residue/Kunz kill ==="
python3 research/etame-matching/verify_q25_residue_kill.py
echo "=== divset residue-injection tests ==="
python3 research/etame-matching/verify_divset_residue.py

echo "=== m3 d6 value-level families ==="
(cd research/etame-matching/m3_d6 && python3 verify_d6.py --full-old)

echo "=== m5 d4 structured families ==="
(cd research/etame-matching/m5_d4 && python3 verify_d4.py)

echo "=== m2 d8 W-side and equality families (coordinator-checked) ==="
(cd research/etame-matching/m2_d8 && python3 verify_w_side.py)

echo "=== m7 d5 capping reduction ==="
(cd research/etame-matching/m7_d5 && python3 verify_d5.py)

echo "=== m8 d1 e<=3 theorem and residue controls ==="
(cd research/etame-matching/m8_d1 && bash run_all.sh)

echo "=== m4 d7 factorization / vm<=2 ==="
(cd research/etame-matching/m4_d7 && bash run.sh)

echo "=== m1 audit minimum-margin cases ==="
(cd research/etame-matching/m1_audit && python3 verify_min_cases.py)

echo "ALL ETAME-MATCHING CHECKS PASSED"
