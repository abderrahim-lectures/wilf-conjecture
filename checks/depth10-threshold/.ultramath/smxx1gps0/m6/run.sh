#!/usr/bin/env bash
# Single reproduction command for the m6 (smxx1gps0, d1) package.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
OMP_NUM_THREADS=1 python3 verify_all.py > logs/verify_all.out 2>&1
python3 chamber_check.py > logs/chamber_check.out 2>&1
g++ -O3 -std=c++17 enum_shift.cpp -o .enum_shift_bin
./.enum_shift_bin 8 10 12 > logs/enum_shift_m8.out
./.enum_shift_bin 9 10 12 > logs/enum_shift_m9.out
rm -f .enum_shift_bin
if grep -q 'violNon=[1-9]' logs/enum_shift_m8.out logs/enum_shift_m9.out; then
  echo "enum_shift found a non-concentrated shift violation" >&2
  exit 1
fi
echo "verify_all: PASS; enum_shift m<=9: 0 non-concentrated shift<Phi violations"
tail -3 logs/verify_all.out
