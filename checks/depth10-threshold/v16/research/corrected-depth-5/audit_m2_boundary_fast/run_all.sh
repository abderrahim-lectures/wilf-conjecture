#!/usr/bin/env bash
# Single reproduction command for member m2 (swarm smxz9sn7u, direction d3):
# coarse 4-cell exact boundary support-{1,2} certificates.
# All certificate assertions use exact int / fractions.Fraction only.
set -euo pipefail
cd "$(dirname "$0")"
echo "== SHA256 manifest check =="
sha256sum -c SHA256SUMS.txt
echo "== coarse/fine cell containment check q=5..27 =="
python3 check_coarse_containment.py --qmin 5 --qmax 27
echo "== exact independent verification of saved boundary certificates =="
for q in 8 9 10 11 12 13 14 15 16 26 27; do
  python3 verify_boundary_fast.py --q "$q" "certs/q${q}_boundary_fast.jsonl"
done
echo "ALL M2 SMXZ9SN7U COARSE BOUNDARY CERTIFICATES VERIFIED EXACTLY"
