#!/usr/bin/env bash
# Single reproduction/verification command for D_q4_L40:
# exact reduction chain and exact search state of (q,|L|)=(4,40).
# Usage: bash run_all.sh [--saved-only] [--deep-enum]
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"
mkdir -p build results work
g++ -O3 -std=c++17 -o build/search_q4 src/search_q4.cpp
g++ -O2 -std=c++17 -o build/enum_signatures_fast src/enum_signatures_fast.cpp
g++ -O2 -std=c++17 -o build/verify_scan src/verify_scan.cpp
exec python3 src/verify_all.py "$@"
