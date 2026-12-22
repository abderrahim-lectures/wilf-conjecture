#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "== top-layer theorem exact checks =="
python3 scripts/verify_top_layer_Bq.py
echo "== q=11 base certificates =="
python3 scripts/verify_gen_certs.py 11 3 3 out/base_q11_n3.jsonl.gz
python3 scripts/verify_gen_certs.py 11 4 4 out/base_q11_n4.jsonl.gz
python3 scripts/verify_gen_certs.py 11 5 5 out/base_q11_n5.jsonl.gz
python3 scripts/verify_gen_certs.py 11 6 6 out/base_q11_n6.jsonl.gz
echo "== q=12 base certificates =="
python3 scripts/verify_gen_certs.py 12 3 3 out/base_q12_n3.jsonl.gz
python3 scripts/verify_gen_certs.py 12 4 4 out/base_q12_n4.jsonl.gz
python3 scripts/verify_gen_certs.py 12 5 5 out/base_q12_n5.jsonl.gz
python3 scripts/verify_gen_certs.py 12 6 6 out/base_q12_n6.jsonl.gz
echo "ALL M6 VERIFICATIONS PASSED"
