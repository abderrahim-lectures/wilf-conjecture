#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 semigroup_tame_kunz.cpp -o .semigroup_tame_kunz
python3 -u check_divsets.py
python3 -u check_semigroups.py ./.semigroup_tame_kunz
python3 -u check_q25_wall.py
rm -f .semigroup_tame_kunz
echo "ALL CHECKS PASSED"
