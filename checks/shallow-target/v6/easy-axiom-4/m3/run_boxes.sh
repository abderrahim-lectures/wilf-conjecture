#!/usr/bin/env bash
# Re-run all exact box/family scans of member m3 (swarm smxyihfw5).
# All calculations are exact integer arithmetic in the C++ sources.
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o ideal_box ideal_box.cpp
g++ -O2 -std=c++17 -o h_reduced h_reduced.cpp
g++ -O2 -std=c++17 -o fam12 fam12.cpp

echo "=== NEW IDEAL BOXES (all pairs with alpha<=gap) ==="
: > boxes_new.out
for args in \
  "5 5 5" "5 6 4" "5 7 5" "5 8 4" "5 9 4" \
  "6 4 6" "6 5 4" "6 6 4" "6 6 5" \
  "7 3 6" "7 4 4" "7 4 5" "7 5 4" \
  "8 3 5" "8 4 4" "8 4 5" \
  "9 3 4" "9 3 5" "9 4 2" \
  "10 3 4"; do
  ./ideal_box $args | tee -a boxes_new.out
done

echo "=== H eta=1 REDUCED SCANS (u>s,e<m => Hm>=2) ==="
: > h_reduced.out
for args in "7 5" "8 4" "8 5" "9 3" "10 3" "11 3" "12 4"; do
  ./h_reduced $args | tee -a h_reduced.out
done

echo "=== {1,2} FAMILY NODE-1 SCAN m=2..26 ==="
./fam12 26 > fam12.out
tail -5 fam12.out

echo "ALL M3 BOX/FAMILY SCANS DONE"
