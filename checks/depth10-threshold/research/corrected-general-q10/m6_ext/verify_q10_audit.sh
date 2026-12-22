#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "== partition coverage n=9,10 =="
python3 scripts/check_partition_coverage.py
echo "== independent audit of m1 q=10 base certs (slow) =="
for f in base_n3_4 base_n5_6 base_n7 base_n8 base_n9_p0 base_n9_p1 base_n10_p0 base_n10_p1 base_n10_p2 base_n10_p3; do
  python3 scripts/check_q10_base.py "../m1/certs/${f}.jsonl.gz"
done
echo "Q10 AUDIT PASSED"
