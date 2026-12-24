#!/usr/bin/env bash
# D8 independent audit package run_all.
# Usage: bash run_all.sh [--saved-only|--full]
#   --saved-only (default): runs all D8 independent audit scripts over the
#     saved beyond-11 artifacts (K=12 saved/stream/reduced/engines, CASE12
#     output parsers for D6/D7, D1, K6, K8, K7 if present), then regenerates
#     and checks D8_audit/SHA256SUMS.
#   --full: same plus a fresh 59 s K=12 raw-stream rerun.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"
MODE="${1:---saved-only}"
case "$MODE" in
  --saved-only|saved|"") STREAM_ARGS="";;
  --full) STREAM_ARGS="--rerun";;
  *) echo "usage: bash run_all.sh [--saved-only|--full]" >&2; exit 2;;
esac
mkdir -p logs work

echo "== D8 step restore_inputs =="
python3 scripts/restore_inputs.py
echo "== D8 step audit_k12_saved =="
python3 scripts/audit_k12_saved.py
echo "== D8 step audit_k12_stream =="
python3 scripts/audit_k12_stream.py $STREAM_ARGS
echo "== D8 step audit_k12_prereduced =="
python3 scripts/audit_k12_prereduced.py
echo "== D8 step audit_k12_engines =="
python3 scripts/audit_k12_engines.py
echo "== D8 step audit_d1_q4_L34 =="
python3 scripts/audit_d1_q4_L34.py
echo "== D8 step audit_k6_general =="
python3 scripts/audit_k6_general.py
if [ -d ../K8_189 ]; then
  echo "== D8 step audit_k8_189 =="
  python3 scripts/audit_k8_189.py
fi
if [ -d ../K7_p4ge2 ] && [ -f scripts/audit_k7_p4ge2.py ]; then
  echo "== D8 step audit_k7_p4ge2 =="
  python3 scripts/audit_k7_p4ge2.py
fi
if [ -f ../K12_forced/data/k12_forced_cases_search.txt ]; then
  echo "== D8 step verify_case12 forced =="
  python3 scripts/verify_case12_outputs.py --kind forced \
    --cases ../K12_forced/data/k12_forced_cases_search.txt \
    --allowed ../K12_forced/data/k12_allowed_full.txt \
    --outputs-dir ../K12_forced/outputs/shards --shards 48 \
    --cert-json logs/case12_forced_independent.json
fi
if [ -f ../K12_nonforced/data/k12_nonforced_cases.txt ]; then
  echo "== D8 step verify_case12 nonforced =="
  python3 scripts/verify_case12_outputs.py --kind nonforced \
    --cases ../K12_nonforced/data/k12_nonforced_cases.txt \
    --allowed ../K12_nonforced/data/k12_nonforced_allowed.txt \
    --outputs-dir ../K12_nonforced/outputs/nonforced_shards --shards 32 \
    --shard-mode contiguous_tau_nallow \
    --shard-cases-dir ../K12_nonforced/work/shards \
    --cert-json logs/case12_nonforced_independent.json
fi
echo "== D8 step manifest =="
python3 ../make_manifest.py --root . --out SHA256SUMS
sha256sum -c SHA256SUMS --quiet
echo "D8_AUDIT_MANIFEST_OK"
echo "D8_AUDIT_RUN_ALL_PASSED"
