#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py | tee verify.out
g++ -O2 -std=c++17 -o enum_profiles_bin enum_profiles.cpp
./enum_profiles_bin 50 0 | tee enum50.out
rm -f enum_profiles_bin
