#!/usr/bin/env bash
# Single reproduction/verification command for D8_q4_L39:
# exact exclusion of (q,|L|)=(4,39).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"
mkdir -p build results
g++ -O3 -std=c++17 -o build/search_q4 src/search_q4.cpp
exec python3 src/verify_all.py "$@"
