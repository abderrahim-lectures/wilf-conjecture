#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Deterministic exact C++ scan: m=3..12, 1 <= k_r <= 6.
g++ -O2 -std=c++17 scan_m4.cpp -o scan_m4
./scan_m4 3 12 6 > scan_m4.out
sha256sum scan_m4.out scan_m4.cpp > scan_m4.sha256

# Exact Python verifier (also cross-checks scan_m4.out counts and hash).
python3 verify_m4.py

rm -f scan_m4
echo "RUN_ALL CHECKS PASSED"
