#!/usr/bin/env bash
# Single reproduction command for member m2 (swarm smxyigmus, direction d3):
# exact dual certificates closing depths q = 23, 24, 25 for W_0 >= B_q(n).
# Every assertion uses Python int / fractions.Fraction only (LP solvers are
# discovery oracles inside the generator; the verifier does not use floats).
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check_inputs.py
python3 scripts/verify_q_par.py --q 23 --procs 4 certs/q23_all.jsonl.gz
python3 scripts/verify_q_par.py --q 24 --procs 4 certs/q24_all.jsonl.gz
python3 scripts/verify_q_par.py --q 25 --procs 4 certs/q25_all.jsonl.gz
echo "ALL M2 SMXYIGMUS DEPTH 23..25 CERTIFICATES VERIFIED EXACTLY"
