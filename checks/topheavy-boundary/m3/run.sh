#!/usr/bin/env bash
# Single reproduction command for the n=15 type-I q=4 exclusion.
set -euo pipefail
cd "$(dirname "$0")"

echo "== SHA-256 check of data lists =="
sha256sum -c SHA256SUMS

echo "== compile and run exact C++ verifier =="
g++ -O2 -std=c++17 src/verify_n15.cpp -o src/verify_n15
./src/verify_n15 data/survivors_n15_merged_3762rows.txt | tee verify_n15_cpp.out
grep -q "VERIFY_N15 PASSED" verify_n15_cpp.out

echo "== independent exact Python verifier =="
python3 verify_n15.py | tee verify_n15_py.out
grep -q "VERIFY_N15_PY PASSED" verify_n15_py.out

echo "== audit: corrected p3=0 enumeration on saved n=12,13,14 lists =="
g++ -O2 -std=c++17 src/analyze_p0_corrected.cpp -o src/analyze_p0_corrected
(
  cd src
  for f in ../data/survivors_n12_orig_24rows.txt \
           ../data/survivors_n13_merged_203rows.txt \
           ../data/survivors_n14_merged_988rows.txt; do
    echo "== $f"
    ./analyze_p0_corrected "$f" | tail -1
  done
) | tee audit_n12_14.out

echo "== positive controls: exact inequalities on all depth-4 semigroups m<=9 =="
(
  cd src
  python3 poscontrol.py 9 > ../poscontrol_p3.out 2>&1
  python3 poscontrol_p0.py > ../poscontrol_p0.out 2>&1
  python3 poscontrol_bound.py > ../poscontrol_bound.out 2>&1
)
cat poscontrol_p0.out
cat poscontrol_bound.out
grep -q "bad 0" poscontrol_p0.out
grep -q "failures 0" poscontrol_bound.out

echo "ALL N15 TYPE-I CHECKS PASSED"
