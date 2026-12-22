#!/usr/bin/env bash
# Single reproduction command for member m6 (swarm smxyigmus):
#   (1) exact diagonal-chain reduction of the cap LP + exact cap table q=17..200
#   (2) margin propagation along the truncation chain (residual list reduction)
# Exact integer/Fraction arithmetic only; no floating point in any assertion.
# Runtime: about 5.5 minutes (verification); about 8 more with --regen.
set -euo pipefail
cd "$(dirname "$0")"
echo "== chain-bound self-check: CH_layer == CH_closed on random (q,n,J) =="
python3 scripts/chain_cap.py
echo "== exact verification of out/cap_table_ext_17_200.jsonl =="
python3 scripts/verify_table.py out/cap_table_ext_17_200.jsonl \
    --qlo 17 --qhi 200 \
    --captable ../../../.ultramath/smxxp7k8a/m6/out/cap_table.json
if [ "${1:-}" = "--regen" ]; then
  echo "== regenerating certificate tables from scratch =="
  python3 scripts/make_table.py 17 200 out/cap_table_ext_17_200.jsonl
  python3 scripts/make_margin.py
  python3 scripts/make_margin_ext.py
fi
echo "== margin propagation: effective cutoffs + exact verification =="
python3 scripts/make_jeff.py
python3 scripts/verify_margin.py
echo "ALL M6 (smxyigmus) CHECKS PASSED"
