#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 star_search.cpp -o .star_search_bin
python3 -u verify_all.py
./.star_search_bin exhaustive_triples 32 7 4 4 2>.tmp_risky.log
python3 -u verify_lines.py .tmp_risky.log > .tmp_exact.out
if grep -q "'margin': -" .tmp_exact.out; then echo "NEGATIVE MARGIN FOUND"; exit 1; fi
echo "RERUN EXHAUSTIVE m=32 weight(7,4,4): $(grep -c '^RISKY' .tmp_risky.log) risky cases exact-checked, no negative margin"
rm -f .star_search_bin .tmp_risky.log .tmp_exact.out
echo "ALL M8 CHECKS PASSED"
