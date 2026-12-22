#!/usr/bin/env bash
# Single reproduction command for the m5 (swarm smxy1oera) depth 18..22 package.
# Exact integer/Fraction arithmetic only; no floating point in any certificate
# assertion.  (Full run re-checks ~38000 records; allow a few hours on 1 core.)
set -euo pipefail
cd "$(dirname "$0")"
python3 check_inputs_and_truncation.py
python3 verify_q.py --q 18 certs/new_q18.jsonl.gz
python3 verify_q.py --q 19 certs/new_q19.jsonl.gz
python3 verify_q.py --q 20 certs/new_q20.jsonl.gz
python3 verify_q.py --q 21 certs/new_q21_a.jsonl.gz certs/new_q21_b1.jsonl.gz certs/new_q21_b2.jsonl.gz
python3 verify_q.py --q 22 certs/new_q22_a.jsonl.gz certs/new_q22_b1.jsonl.gz certs/new_q22_b2.jsonl.gz
echo "ALL M5 DEPTH 18..22 VERIFICATIONS PASSED"
