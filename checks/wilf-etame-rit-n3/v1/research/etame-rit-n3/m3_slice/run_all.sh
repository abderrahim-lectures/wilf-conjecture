#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
echo "== compile exact C residue-injection checker =="
gcc -O2 -o resinj resinj.c
echo "== enumerate max-degree<=4 downsets, canonical wild shapes, exact margins =="
python3 scan_d4_exact.py wild_d4_canon.txt
echo "== canonical all s=3 shapes D<=4 and find all residue-injective ones =="
python3 gen_all_d4_canon.py
./resinj all_d4_canon.txt > inj_d4_canon.txt
echo "== coordinate-box scans 4x4x4, 5x3x3, 5x4x3 =="
python3 scan_box.py 4 4 4 wild_box444.txt
python3 scan_box.py 5 3 3 wild_box533.txt
python3 scan_box.py 5 4 3 wild_box543.txt
echo "== full exact verifier =="
python3 verify_package.py
