#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -o verify verify.cpp
python3 verify.py
./verify 2 12 6
./verify 13 13 6
