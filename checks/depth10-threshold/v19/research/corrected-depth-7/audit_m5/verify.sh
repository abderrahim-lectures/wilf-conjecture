#!/usr/bin/env bash
# Single reproduction command for the m5/d6 depth-28 reduction audit package.
set -euo pipefail
cd "$(dirname "$0")"
for gz in ../../corrected-depth-6/depth28/certs/q28_residual_v2.jsonl.gz ../../corrected-depth-6/depth28/certs/q28_residual.jsonl.gz ../../corrected-depth-6/depth28/certs/q28_residual_m2_free.jsonl.gz ../../corrected-depth-6/depth28/certs/q28_residual_m2_cells.jsonl.gz; do
  raw="${gz%.gz}"
  if [ ! -f "$raw" ]; then gunzip -k "$gz"; fi
done
python3 audit_q28_reduction.py
python3 verify_boundary_duals.py --procs 2
echo "ALL M5/D6 DEPTH-28 REDUCTION AUDIT CHECKS PASSED"
