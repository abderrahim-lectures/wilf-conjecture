#!/usr/bin/env bash
# Single reproduction command for member m2 (swarm smxy1oera):
# exact fixed-(q,3) support-{1,2} minima for q=4..7 over all multiplicities,
# plus n=2 zero-minimum witnesses and supplementary minimal-multiplicity scans.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
echo "== 1. Exact LP dual certificates =="
python3 code/verify_lp.py | tee logs/verify_lp.log
echo "== 2. Compile exact finite enumerator =="
g++ -O3 -std=c++17 -o code/finite_support code/finite_support.cpp
g++ -O3 -std=c++17 -o code/finite_n2 code/finite_n2.cpp
echo "== 3. Exact finite enumerations (all support-{1,2} n=3 configurations up to M) =="
./code/finite_support 4 18 | tee logs/finite_q4_n3.log
./code/finite_support 5 49 | tee logs/finite_q5_n3.log
./code/finite_support 6 47 | tee logs/finite_q6_n3.log
./code/finite_support 7 90 | tee logs/finite_q7_n3.log
echo "== 4. Exact n=2 finite checks (supplementary) =="
for q in 4 5 6 7; do ./code/finite_n2 "$q" 100 | tee "logs/finite_q${q}_n2.log"; done
echo "== 5. From-definitions witness verification =="
python3 code/witness_check_q57.py | tee logs/witness_check.log
echo "== 6. Exact CAD verification (q=4,5,6,7 n=3; ~4-6 min) =="
python3 code/verify_cad_q57.py > logs/cad_q57_verify.log 2>&1
tail -25 logs/cad_q57_verify.log
echo "== 7. Assembly arithmetic check =="
python3 code/assembly_check.py | tee logs/assembly_check.log
echo "ALL M2 VERIFICATIONS PASSED"
