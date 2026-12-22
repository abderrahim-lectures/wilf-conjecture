#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "== verify LP dual certificates =="
python3 verify_lp.py
echo "== exact finite enumeration m<=47 =="
g++ -O3 -std=c++17 -o finite_q6n3 finite_q6n3.cpp
./finite_q6n3 47
echo "== witness from-definitions check =="
python3 witness_check.py
echo "== exact CAD cell decomposition =="
python3 cad_verify.py
echo "ALL CHECKS PASSED"
