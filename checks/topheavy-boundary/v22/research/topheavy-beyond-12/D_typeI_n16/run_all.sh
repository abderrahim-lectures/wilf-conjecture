#!/usr/bin/env bash
# Single reproduction command for the n=16 type-I q=4 screen/obstruction package.
set -euo pipefail
cd "$(dirname "$0")"
MODE="${1:-}"

echo "== SHA-256 manifest check (sources/scripts/data/report) =="
sha256sum -c SHA256SUMS

echo "== compile exact tools =="
g++ -O3 -std=c++17 src/screen_v2.cpp -o bin/screen_v2
g++ -O3 -std=c++17 scripts/verify_n16.cpp -o bin/verify_n16

echo "== screen n=12 positive control (accepted 18-row SHA) =="
rm -rf work/control_n12
mkdir -p work/control_n12
( cd work/control_n12 && ../../bin/screen_v2 12 0 1 > n12.out 2> n12.err )
{
  cat work/control_n12/n12.out
  sha256sum work/control_n12/survivors_n12.txt
} | tee logs/control_n12.out
grep -q "SUMMARY n=12 .*survivors=18" logs/control_n12.out
grep -q "f9e2327fa59f96708ec9403ce48984fb59fdf8e95b4d0da334ff324cb178a1dc" logs/control_n12.out
rm -f work/control_n12/pre_survivors_n12.txt work/control_n12/profile_survivors_n12.txt
echo "SCREEN_N12_CONTROL PASSED"

echo "== merge and verify 16 screen partitions =="
python3 scripts/merge_screen.py | tee logs/merge_screen.out
grep -q "MERGE_SCREEN PASSED" logs/merge_screen.out

echo "== exact C++ verifier =="
./bin/verify_n16 . | tee logs/verify_n16_out.txt
grep -q "VERIFY_N16 PASSED" logs/verify_n16_out.txt

echo "== positive control on 20,066 actual depth-4 semigroups m<=9 =="
python3 scripts/poscontrol_n16.py | tee logs/poscontrol_n16.out
grep -q "POSCONTROL_N16 PASSED" logs/poscontrol_n16.out

if [ "$MODE" = "--full-python" ]; then
  echo "== independent exact Python verifier (~8 min) =="
  python3 scripts/verify_n16.py | tee logs/verify_n16_py.out
  grep -q "VERIFY_N16_PY PASSED" logs/verify_n16_py.out
fi

echo "ALL N16 TYPE-I CHECKS PASSED"
