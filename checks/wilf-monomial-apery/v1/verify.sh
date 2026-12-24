#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .scratch
for s in verify_s4_monomial.py verify_two_sided_box.py verify_d1_genus13.py verify_qw_length.py verify_qw_colon_wall.py verify_band_cover.py verify_band_algebra.py verify_named_families.py verify_candidates_census.py verify_residual_cells.py verify_lower_bound_walls.py; do
  python3 "research/monomial-ideal-apery/$s" > ".scratch/${s%.py}.out"
  tail -n 1 ".scratch/${s%.py}.out"
done
rm -rf .scratch
echo MONOMIAL_IDEAL_APERY_VERIFY_PASSED
