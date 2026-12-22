#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
echo "== Task 4 exact verification (m4 / d4) =="
python3 verify_task4.py | tee verify_out.txt
echo "== C++ enumerator recompilation check (m<=8, q=10..12) =="
g++ -O2 -std=c++17 enum_split.cpp -o .enum_split_chk
rm -rf .run_tmp && mkdir .run_tmp
(cd .run_tmp && ../.enum_split_chk 8 10 12 5 > split_m8_chk.txt 2>/dev/null)
diff -q .run_tmp/split_m8_chk.txt split_m8_q12.txt
rm -rf .run_tmp .enum_split_chk
echo "== SHA256SUMS =="
sha256sum -c SHA256SUMS
echo "run.sh: ALL TASK-4 CHECKS PASSED"
