#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_d4.py
sha256sum -c SHA256SUMS
# quick exact recompilation check of the m<=8,q<=12 enumeration table
g++ -O2 -std=c++17 enum_min_cum.cpp -o .enum_min_cum_chk
./.enum_min_cum_chk 8 12 > .enum_min_m8_q12.chk
diff -q .enum_min_m8_q12.chk small_cell_min_m8_q12.out
rm -f .enum_min_cum_chk .enum_min_m8_q12.chk
echo "verify.sh: ALL CHECKS PASSED"
