#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o scan scan.cpp
./scan 12 5 > scan.out
sha256sum -c scan.sha256
python3 verify.py
