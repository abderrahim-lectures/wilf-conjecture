#!/usr/bin/env bash
# Single reproduction command for research/monomial-ideal-apery.
# Exact integer arithmetic only; each verifier writes its certificate JSON.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE/../.."
for s in \
  verify_s4_monomial.py \
  verify_two_sided_box.py \
  verify_d1_genus13.py \
  verify_qw_length.py \
  verify_qw_colon_wall.py \
  verify_band_cover.py \
  verify_band_algebra.py \
  verify_named_families.py \
  verify_candidates_census.py \
  verify_residual_cells.py \
  verify_lower_bound_walls.py; do
  echo "=== $s ==="
  mkdir -p .scratch/monomial-ideal-apery
  python3 "research/monomial-ideal-apery/$s" > ".scratch/monomial-ideal-apery/${s%.py}.out"
  tail -n 3 ".scratch/monomial-ideal-apery/${s%.py}.out"
done
if [ -f research/monomial-ideal-apery/add_axiom_nodes.py ]; then
  echo "=== add_axiom_nodes.py ==="
  python3 research/monomial-ideal-apery/add_axiom_nodes.py
  echo "=== axiom-path check/build ==="
  python3 tools/scripts/axiom-path.py check
  python3 tools/scripts/axiom-path.py build >/dev/null
fi
echo "MONOMIAL_IDEAL_APERY_ALL_OK"
