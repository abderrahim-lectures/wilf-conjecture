#!/usr/bin/env bash
# Exact reproduction script for .ultramath/smxx1hage/m1 (d5 local surgery).
# All assertions use Python integers / fractions.Fraction only.
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_surgery.py | tee out_verify_surgery.txt
python3 census_surgery.py 8 6 | tee out_census_q8Q6.txt
python3 census_surgery.py 9 5 | tee out_census_q9Q5.txt
python3 census_surgery.py 10 4 | tee out_census_q10Q4.txt
python3 verify_family.py | tee out_verify_family.txt
python3 verify_minimal_constraints.py | tee out_verify_minimal_constraints.txt
python3 verify_sum_bound.py | tee out_verify_sum_bound.txt
echo "ALL d5 LOCAL-SURGERY CHECKS PASSED"
