#!/usr/bin/env bash
# Regenerate the exact dual certificate files of this directory.
set -euo pipefail
cd "$(dirname "$0")"
PROCS="${PROCS:-4}"
mkdir -p certs
python3 gen_certs.py 11 --dneg dneg_q11.json --outfree certs/free_q11.jsonl.gz \
  --outcell certs/cell_q11.jsonl.gz --bad bad_q11.json --procs "$PROCS"
python3 gen_certs.py 12 --dneg dneg_q12.json --outfree certs/free_q12.jsonl.gz \
  --outcell certs/cell_q12.jsonl.gz --bad bad_q12.json --procs "$PROCS"
