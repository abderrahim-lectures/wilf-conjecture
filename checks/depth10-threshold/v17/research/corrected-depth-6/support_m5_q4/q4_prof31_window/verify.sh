#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -o scripts/enum_prof31 scripts/enum_prof31.cpp
g++ -O2 -o scripts/check_lemma scripts/check_lemma.cpp
scripts/enum_prof31 50 > .enum50.tmp && diff -u logs/finite_q4_prof31_M50.log .enum50.tmp
rm -f .enum50.tmp
scripts/enum_prof31 10 > .enum10.tmp && diff -u logs/finite_q4_prof31_M10.log .enum10.tmp
rm -f .enum10.tmp
scripts/check_lemma 80 > .lemma80.tmp && diff -u logs/lemma_box_m80.log .lemma80.tmp
rm -f .lemma80.tmp
python3 scripts/verify.py
echo "VERIFY.SH: ALL CHECKS PASSED"
