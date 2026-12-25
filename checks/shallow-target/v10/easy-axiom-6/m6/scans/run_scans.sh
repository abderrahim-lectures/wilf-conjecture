#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o check_eta2_bin check_eta2.cpp
if [ -x check_eta2_bin ]; then B2=./check_eta2_bin; else B2=./check_eta2; fi
if [ ! -x "$B2" ]; then g++ -O2 -std=c++17 -o check_eta2_bin check_eta2.cpp; B2=./check_eta2_bin; fi
if [ ! -x ./check_eta3_bin ]; then g++ -O2 -std=c++17 -o check_eta3_bin check_eta3.cpp; fi
out=scan_output.txt
: > "$out"
echo "=== eta=2 exhaustive q-vector check, Q=3, m=4..14 ===" >> "$out"
for m in 4 5 6 7 8 9 10 11 12 13 14; do "$B2" "$m" 3 >> "$out" 2>&1; done
echo "=== eta=2 exhaustive q-vector check, Q=2, m=4..22 ===" >> "$out"
for m in 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 22; do "$B2" "$m" 2 >> "$out" 2>&1; done
echo "=== eta=2 exhaustive q-vector check, Q=4, m=7..11 ===" >> "$out"
for m in 7 8 9 10 11; do "$B2" "$m" 4 >> "$out" 2>&1; done
echo "=== eta=3 exhaustive q-vector check, Q=3, m=6..14 ===" >> "$out"
for m in 6 7 8 9 10 11 12 13 14; do ./check_eta3_bin "$m" 3 >> "$out" 2>&1; done
sha256sum "$out" > scan_output.sha256
cat scan_output.sha256
