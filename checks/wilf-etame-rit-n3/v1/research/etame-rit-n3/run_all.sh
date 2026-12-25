#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

echo "=== [0] existing RIT residue checks (task 1) ==="
python3 research/etame-matching/verify_divset_residue.py

echo "=== [0b] m8 two-corner / matching controls (task 1) ==="
(cd research/etame-matching/m8_d1 && bash run_all.sh)

echo "=== [1] partial reduction |X1|<=2 and n=2 controls ==="
python3 research/etame-rit-n3/verify_partial.py

echo "=== [2] infinite book families B_r and R_{r1,r2,c} ==="
python3 research/etame-rit-n3/verify_book.py
python3 research/etame-rit-n3/verify_rect_books.py

echo "=== [3] RIT_m and m=19 -> m=20 completion wall ==="
python3 research/etame-rit-n3/verify_walls.py

echo "=== [4] corner bound C<=floor(2sqrt(m)-1) and intermediate refutations ==="
python3 research/etame-rit-n3/verify_corner_bound.py

echo "=== [5] exhaustive 3-variable downsets size<=20 ==="
python3 research/etame-rit-n3/verify_small_rit.py

echo "=== [6] supplementary m8 d6 analytic lifting/book package ==="
(cd research/etame-rit-n3/m8_d6 && python3 verify_d6.py)

echo "=== [7] supplementary m5 cyclic/marginal/box package ==="
(cd research/etame-rit-n3/m5_cyclic && python3 verify_cyclic.py)

echo "=== [8] supplementary m6 infinite wild family / carry package ==="
(cd research/etame-rit-n3/m6_alg && python3 verify_all.py | tail -5)

echo "=== [9] supplementary m3 corner<=3 theorem / box data ==="
(cd research/etame-rit-n3/m3_slice && python3 verify_package.py | tail -5)

echo "=== [10] supplementary m4 matching formulas / counterexamples ==="
(cd research/etame-rit-n3/m4_match && python3 src/verify_families.py | tail -5)

echo "ALL ETAME-RIT-N3 CHECKS PASSED"
