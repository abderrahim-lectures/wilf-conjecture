#!/usr/bin/env bash
# Single reproduction command for member m4 (swarm smxym6ggh), direction d5:
# proof-producing LRAT certificate layer for q=9 carry-form CNFs.
set -euo pipefail
cd "$(dirname "$0")"

CERTS_GLOB="../../smxy17dm3/m2/certs/cert_delta*.jsonl"

echo "== 1. compile exact C++ LRAT checker =="
g++ -O2 -std=c++17 -Wall -Wextra -o lrat_check lrat_check.cpp

echo "== 2. checker/witness self-tests =="
python3 test_suite.py

echo "== 3. baseline encoder source hashes =="
sha256sum -c baseline_sources.sha256

echo "== 4. compact index =="
python3 make_index.py --manifest certs/manifest.jsonl --out certs/manifest.idx.tsv

echo "== 5. independent full manifest re-run (CNF rebuild + LRAT checking) =="
python3 verify_manifest.py \
  --manifest certs/manifest.jsonl \
  --cert-glob "${CERTS_GLOB}" \
  --out certs/verify.out.json

echo "== 5b. complete pre-SAT-empty layer verification =="
python3 verify_manifest.py \
  --manifest empty_certs/manifest.jsonl \
  --cert-glob "${CERTS_GLOB}" \
  --out empty_certs/verify.out.json

echo "== 6. independent pure-Python RUP sample cross-check =="
python3 ref_check_manifest.py \
  --manifest certs/manifest.jsonl \
  --cert-glob "${CERTS_GLOB}" --limit 8

echo "== 7. independent KISSAT sample cross-check =="
python3 crosscheck_kissat.py \
  --manifest certs/manifest.jsonl \
  --cert-glob "${CERTS_GLOB}" --limit 8

echo "ALL M4-D5 LRAT CERTIFICATE LAYER CHECKS PASSED"
