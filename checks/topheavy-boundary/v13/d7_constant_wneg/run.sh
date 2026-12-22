#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 -o scan_exact scan_exact.cpp
./scan_exact control > .scan_control.tmp
./scan_exact box 11 100 4 8 > .scan_box.tmp
./scan_exact a1 120 12 > .scan_a1.tmp
./scan_exact high 22 40 > .scan_high.tmp
./scan_exact random 50000 20261222 > .scan_random.tmp
cmp .scan_control.tmp scan_control.out
cmp .scan_box.tmp     scan_box.out
cmp .scan_a1.tmp      scan_a1.out
cmp .scan_high.tmp    scan_high.out
cmp .scan_random.tmp  scan_random.out
rm -f .scan_control.tmp .scan_box.tmp .scan_a1.tmp .scan_high.tmp .scan_random.tmp
python3 verify_wneg.py
sha256sum -c SHA256SUMS
rm -f scan_exact
