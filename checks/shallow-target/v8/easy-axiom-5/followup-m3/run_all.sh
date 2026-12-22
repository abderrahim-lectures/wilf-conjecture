#!/bin/sh
set -e
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o scan_eta1 scan_eta1.cpp
./scan_eta1 12 5 > scan_eta1.out
sha256sum -c scan_eta1.sha256
python3 verify.py
