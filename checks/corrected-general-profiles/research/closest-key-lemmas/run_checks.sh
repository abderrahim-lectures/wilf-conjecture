#!/usr/bin/env bash
# Single-command reproduction of all exact checks for results/closest-key-lemmas.md.
# Run from the repository root.
set -euo pipefail
python3 research/closest-key-lemmas/verify_analytic.py
python3 research/closest-key-lemmas/m4/verify_bound.py
if [ -f research/closest-key-lemmas/q9_B9_certs_n3_8.jsonl.gz ]; then
  CERT=research/closest-key-lemmas/q9_B9_certs_n3_8.jsonl.gz
elif [ -f research/closest-key-lemmas/q9_B9_certs_n3_8.jsonl ]; then
  CERT=research/closest-key-lemmas/q9_B9_certs_n3_8.jsonl
else
  echo "certificate file missing: run gen_q9_certs.py 3 8 research/closest-key-lemmas/q9_B9_certs_n3_8.jsonl 4" >&2
  exit 1
fi
python3 research/closest-key-lemmas/audit_q9_parallel.py "$CERT" 4
python3 research/closest-key-lemmas/audit_q9_cross_parallel.py "$CERT" 4
