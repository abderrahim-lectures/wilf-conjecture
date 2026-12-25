#!/usr/bin/env bash
# Re-runnable exact verifier for K=7 near-miss extension p4=26..36 (plus 6..25 regression).
set -euo pipefail
cd "$(dirname "$0")"
echo "== accepted p4=6..25 regression verifier (m6 copy, byte-identical) =="
python3 scripts/verify_p4_ext.py | tee logs/verify_p4_ext_6_25.out | tail -4
grep -q "K7_P4_EXT_VERIFY_PASSED" logs/verify_p4_ext_6_25.out
echo "== extended p4=6..36 exact verifier =="
python3 scripts/verify_p4_ext_6_36.py | tee logs/verify_p4_ext_6_36.out
grep -q "K7_P4_EXT_6_36_VERIFY_PASSED" logs/verify_p4_ext_6_36.out
echo "K7_EXT_ALL_CHECKS_PASSED"
