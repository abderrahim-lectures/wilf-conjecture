#!/bin/bash
# Single reproduction script for research/topheavy-beyond-11/K8_189 (D3).
# Usage (from repository root or anywhere):
#   bash research/topheavy-beyond-11/K8_189/run_all.sh --saved-only   # exact verifier on saved artifacts (~2 s)
#   bash research/topheavy-beyond-11/K8_189/run_all.sh --full         # rebuild, regenerate, rerun all searches/audits/controls, verify
set -euo pipefail
PKG="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$PKG"
MODE="${1:---saved-only}"
if [ "$MODE" = "--saved-only" ]; then
  sha256sum -c SHA256SUMS --quiet
  python3 src/verify_k8_189.py --saved-only | tee logs/verify_saved_only.log
  echo "K8_189_SAVED_ONLY_OK"
elif [ "$MODE" = "--full" ]; then
  echo "[full] rebuilding exact binaries from pinned sources"
  g++ -O3 -march=native -std=c++17 -o build/search_k_o3 src/inherited/search_k.cpp
  g++ -O3 -march=native -std=c++17 -o build/search_k8_gen src/search_k8_gen.cpp
  g++ -O3 -march=native -std=c++17 -o build/audit_k8_lemmas src/audit_k8_lemmas.cpp
  g++ -O3 -march=native -std=c++17 -o build/audit_d3_used src/audit_d3_used.cpp
  echo "[full] regenerating data and reduction from raw sols_k8.txt"
  python3 src/gen_data.py | tee logs/gen_data.log
  python3 src/inherited/reduce_nonforced.py 8 --d3 exact --datadir data --write \
      --json data/reduction_summary.json | tee logs/reduce_nonforced.log
  python3 src/make_cases.py | tee logs/make_cases.log
  echo "[full] rerunning 32 shards and comparing byte-identically to saved outputs"
  rm -rf work/full_rerun
  mkdir -p work/full_rerun/shards
  for s in $(seq 0 31); do
    ss=$(printf "%02d" "$s")
    build/search_k8_gen --batch data/k8_189_cases.txt data/k8_189_allowed.txt \
        work/full_rerun/shards/shard_${ss}_of_32.txt "$s" 32 \
        > "logs/full_shard_${ss}_stdout.log" 2> "logs/full_shard_${ss}_stderr.log"
    cmp "work/full_rerun/shards/shard_${ss}_of_32.txt" "outputs/shard_${ss}_of_32.txt"
  done
  echo "[full] rerunning NONE-allowed-mode cross-check"
  rm -f work/full_rerun/none.txt
  build/search_k8_gen --batch data/k8_189_cases.txt NONE work/full_rerun/none.txt 0 1 \
      > logs/full_none_stdout.log 2> logs/full_none_stderr.log
  cmp work/full_rerun/none.txt outputs/k8_189_none_mode.txt
  echo "[full] running positive controls and audits"
  python3 src/controls.py > logs/controls.log 2>&1
  build/audit_k8_lemmas data/d3 18 83 200 100 > logs/lemmas_k8_audit.log 2> logs/lemmas_k8_audit.stderr
  build/audit_d3_used m4all > logs/d3_m4_brute.txt
  build/audit_d3_used m5all > logs/d3_m5_brute.txt
  : > logs/d3_m6_brute.txt
  for L in $(seq 1 60); do build/audit_d3_used one 6 "$L" >> logs/d3_m6_brute.txt; done
  python3 src/merge_results.py | tee logs/merge_results.log
  python3 src/verify_k8_189.py --full | tee logs/verify_full.log
  rm -rf work/full_rerun
  echo "K8_189_FULL_OK"
else
  echo "usage: $0 [--saved-only|--full]" >&2
  exit 1
fi
