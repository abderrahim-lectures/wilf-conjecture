#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_regionB.py
python3 verify_clean.py
g++ -O2 -o clean_q4_enum clean_q4_enum.cpp
./clean_q4_enum 80 6 | tee clean_q4_enum_80_6.out
g++ -O2 -o regionB_enum regionB_enum.cpp
./regionB_enum 100 4 | tee regionB_enum_100_4.out
