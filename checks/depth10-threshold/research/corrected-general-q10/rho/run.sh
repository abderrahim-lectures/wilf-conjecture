#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 scripts/verify_bacher_candidate.cpp -o scripts/verify_bacher_candidate
echo "=== C++ rho=1 exact verification ==="
./scripts/verify_bacher_candidate 23 26 9 8 7 24 1461141688539 1 1000
echo "=== C++ rho=4 (strict ordinary margin) exact verification ==="
./scripts/verify_bacher_candidate 23 26 9 8 7 24 1461141689000 4 1000
echo "=== C++ q=18,n=10,rho=10 exact verification ==="
./scripts/verify_bacher_candidate 16 19 13 11 9 17 1227709088249 10 17
echo "=== Python independent rho=1 exact verification ==="
python3 scripts/verify_rho1.py
echo "ALL EXACT CHECKS PASSED"
