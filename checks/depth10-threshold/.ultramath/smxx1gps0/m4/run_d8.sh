#!/bin/bash
# Single reproduction command for direction d8 (classical invariants + n=2).
# Exact integer/Fraction arithmetic only in every assertion.
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_d8.py
echo
echo "== optional exhaustive n=2 scans (exact C++ integers) =="
g++ -O2 -std=c++17 search_n2.cpp -o search_n2
./search_n2 80 10 12
g++ -O2 -std=c++17 check_n2_ineq.cpp -o check_n2_ineq
./check_n2_ineq 80 10 12
g++ -O2 -std=c++17 n2_byu.cpp -o n2_byu
./n2_byu 10 100
echo
echo "== exact Kunz cells m<=8 (6s) =="
g++ -O2 -std=c++17 enum_cells.cpp -o enum_cells
./enum_cells 8 10 12 > cells_m8_check.out
grep '^QN' cells_m8_check.out | head -20
echo
echo "D8 REPRODUCTION COMPLETE"
