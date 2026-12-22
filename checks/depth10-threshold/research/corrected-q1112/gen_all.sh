#!/usr/bin/env bash
# Regenerate the exact dual certificate files of research/corrected-q1112/certs/.
# (The q=12 cases n=9..12 are settled analytically by Theorem 2; for the
# non-analytic support-{1,2} boundary profiles n=11,12 we generate our duals.)
set -euo pipefail
cd "$(dirname "$0")"
PROCS="${PROCS:-3}"
mkdir -p certs logs
for qn in "11 7" "11 8" "11 9" "11 10" "11 11" "12 7" "12 8"; do
  set -- $qn
  q=$1; n=$2
  out="certs/q${q}_n${n}.jsonl.gz"
  echo "=== generating q=$q n=$n -> $out (procs=$PROCS) ==="
  python3 gen_certs.py --q "$q" --nlo "$n" --nhi "$n" --out "$out" --procs "$PROCS" --bad "logs/bad_q${q}_n${n}.json"
done
python3 gen_q12_boundary_support12.py
echo "ALL GENERATION DONE"
