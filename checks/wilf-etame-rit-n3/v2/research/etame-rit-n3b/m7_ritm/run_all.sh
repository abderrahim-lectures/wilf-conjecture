#!/usr/bin/env bash
# Single reproduction command for member m7 direction d5 (RIT_m slack analysis).
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o ritm_enum ritm_enum.cpp
./ritm_enum 26 --dump > ritm_enum_m26_dump_check.txt
cmp ritm_enum_m26_dump_check.txt ritm_enum_m26_dump.txt
grep -v '^W ' ritm_enum_m26_dump_check.txt | cmp - ritm_enum_m26_output.txt
rm ritm_enum_m26_dump_check.txt
python3 verify_window.py > verify_window_output_rerun.txt
grep -v 'elapsed' verify_window_output_rerun.txt | cmp - <(grep -v 'elapsed' verify_window_output.txt)
python3 verify_simplices.py > verify_simplices_output_rerun.txt
grep -v 'elapsed' verify_simplices_output_rerun.txt | cmp - <(grep -v 'elapsed' verify_simplices_output.txt)
python3 verify_Yd.py > verify_Yd_output_rerun.txt
grep -v 'elapsed' verify_Yd_output_rerun.txt | cmp - <(grep -v 'elapsed' verify_Yd_output.txt)
python3 verify_exhaustive.py > verify_exhaustive_output_rerun.txt
grep -v 'elapsed' verify_exhaustive_output_rerun.txt | cmp - <(grep -v 'elapsed' verify_exhaustive_output.txt)
python3 verify_2d.py > verify_2d_output_rerun.txt
grep -v 'elapsed' verify_2d_output_rerun.txt | cmp - <(grep -v 'elapsed' verify_2d_output.txt)
rm verify_*_output_rerun.txt
sha256sum ritm_enum.cpp ritm_enum_m26_dump.txt ritm_enum_m26_output.txt \
  verify_window.py verify_simplices.py verify_Yd.py verify_exhaustive.py \
  verify_2d.py verify_window_output.txt verify_simplices_output.txt \
  verify_Yd_output.txt verify_exhaustive_output.txt verify_2d_output.txt
echo "ALL M7 RIT_m CHECKS PASSED"
