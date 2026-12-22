#!/usr/bin/env bash
# Single-command exact reproduction for member m2 (C1 direction).
# Compiles and runs the two exact C++ scanners, then runs the Python
# verifier with exact integer arithmetic only.
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -o c1_q4_scan c1_q4_scan.cpp
g++ -O3 -o c1_random_scan c1_random_scan.cpp
./c1_q4_scan 16 > out_m16.txt &
p16=$!
./c1_q4_scan 17 > out_m17.txt &
p17=$!
./c1_q4_scan 18 > out_m18.txt &
p18=$!
./c1_random_scan 500000 > out_random.txt
wait "$p16" "$p17" "$p18"
python3 verify.py > out_verify.txt
tail -n 1 out_verify.txt
