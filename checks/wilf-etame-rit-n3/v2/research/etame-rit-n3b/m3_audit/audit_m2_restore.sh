#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
rm -rf m2_repro
mkdir m2_repro
cp ../../../research/etame-rit-n3/m2_e4/*.py ../../../research/etame-rit-n3/m2_e4/*.json ../../../research/etame-rit-n3/m2_e4/SHA256SUMS ../../../research/etame-rit-n3/m2_e4/REPORT.md m2_repro/
# The coordinator copy omits these two files; restore them from the original member package.
cp ../../../.ultramath/smy25t8b8/m2/verify_realization_scan.py ../../../.ultramath/smy25t8b8/m2/gen_by_size.py m2_repro/
cmp m2_repro/verify_realization_scan.py ../../../.ultramath/smy25t8b8/m2/verify_realization_scan.py
cmp m2_repro/gen_by_size.py ../../../.ultramath/smy25t8b8/m2/gen_by_size.py
( cd m2_repro && python3 -u verify_all.py --full )
echo 'M2 PACKAGE RESTORED REPRODUCTION PASSED'
