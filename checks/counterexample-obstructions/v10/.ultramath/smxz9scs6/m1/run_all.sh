#!/usr/bin/env bash
# Reproduction for m1 d1 Delta=43 primitive-pair capacity + reflection filter.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p work certs logs
g++ -O3 -std=c++17 -o scripts/filter_scan scripts/filter_scan.cpp
g++ -O3 -std=c++17 -o scripts/verify_arith scripts/verify_arith.cpp
python3 scripts/export_input.py work/alive_input.tsv
./scripts/filter_scan work/alive_input.tsv certs/arith_kill_delta43.jsonl certs/arith_surv_delta43.jsonl 2> logs/filter_scan.log
python3 scripts/make_summary.py
python3 scripts/verify_delta43_filter.py --full | tee logs/verify_filter_full.out
