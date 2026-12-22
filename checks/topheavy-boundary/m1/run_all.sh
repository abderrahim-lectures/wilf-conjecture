#!/usr/bin/env bash
# Single reproduction command for the q=5 |L|=32..35 and q=6 |L|=36,37
# exclusion package. Exact integer search + exact Fraction verification.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
ROOT="$(cd ../../.. && pwd)"
OLD="$ROOT/.ultramath/smxxp4gfx/m1"

mkdir -p logs
g++ -O3 -march=native -fopenmp -o scripts/search_v7 scripts/search_v7.cpp
g++ -O3 -march=native -fopenmp -o scripts/unpruned_search "$OLD/scripts/indep_search.cpp"

# Positive-control equivalence: on 1,109 exhaustive small-m semigroups and
# 2,000 random larger-m q=5 semigroups, the pruned search must exactly match
# the unpruned level-freezing search on leaves/valid/found.
OMP_NUM_THREADS=1 ./scripts/unpruned_search 5 cells/positive_rows.txt > logs/pos_orig_repro.out
./scripts/search_v7 5 cells/positive_rows.txt > logs/pos_v7_repro.out
python3 scripts/check_positive.py logs/pos_orig_repro.out logs/pos_v7_repro.out
OMP_NUM_THREADS=1 ./scripts/unpruned_search 5 cells/positive_random.txt > logs/posrand_orig_repro.out
./scripts/search_v7 5 cells/positive_random.txt > logs/posrand_v7_repro.out
python3 scripts/check_positive.py logs/posrand_orig_repro.out logs/posrand_v7_repro.out

# Exact search over all 5,586 width-LP-feasible rows of cell (5,32).
./scripts/search_v7 5 "$OLD/data/width_feasible_q5_L32.txt" > logs/search_v7_all.out

# Exact re-verification of all upstream Farkas / sharp / width certificates.
python3 "$OLD/scripts/verify_farkas.py" "$OLD/cells/q5_L32/farkas_q5_L32.jsonl.gz" \
    > logs/verify_farkas_merged.out
python3 "$OLD/scripts/verify_sharp_m1.py" "$OLD/data/sharp_farkas_q5_L32.jsonl.gz" \
    > logs/verify_sharp_q5L32.out
python3 "$OLD/scripts/verify_sharp_m1.py" "$OLD/data/width_farkas_q5_L32.jsonl.gz" \
    > logs/verify_width_q5L32.out

# Hash / partition / search-total audit.
python3 scripts/audit_q5_L32_fast.py | tee logs/audit_q5_L32_fast.out

# Cell (5,33): exact search and exact certificate/partition audit.
./scripts/search_v7 5 cells/q5_L33/width_feasible_q5_L33.txt \
    > cells/q5_L33/search_v7_all.out
python3 "$OLD/scripts/verify_farkas.py" cells/q5_L33/farkas_q5_L33.jsonl.gz \
    > cells/q5_L33/verify_farkas.out
python3 scripts/verify_sharp_ours.py cells/q5_L33/sharp_farkas_q5_L33.jsonl.gz \
    > cells/q5_L33/verify_sharp.out
python3 scripts/verify_sharp_ours.py cells/q5_L33/width_farkas_q5_L33.jsonl.gz \
    > cells/q5_L33/verify_width.out
python3 scripts/audit_q5_L33_fast.py | tee cells/q5_L33/audit_q5_L33.out

# Cell (5,34): exact search and exact certificate/partition audit.
./scripts/search_v7 5 cells/q5_L34/width_feasible_q5_L34.txt \
    > cells/q5_L34/search_v7_all.out
python3 "$OLD/scripts/verify_farkas.py" cells/q5_L34/farkas_q5_L34.jsonl.gz \
    > cells/q5_L34/verify_farkas.out
python3 scripts/verify_sharp_ours.py cells/q5_L34/sharp_farkas_q5_L34.jsonl.gz \
    > cells/q5_L34/verify_sharp.out
python3 scripts/verify_sharp_ours.py cells/q5_L34/width_farkas_q5_L34.jsonl.gz \
    > cells/q5_L34/verify_width.out
python3 scripts/audit_q5_L34_fast.py | tee cells/q5_L34/audit_q5_L34.out

# Cell (5,35): exact search and exact certificate/partition audit.
./scripts/search_v7 5 cells/q5_L35/width_feasible_q5_L35.txt \
    > cells/q5_L35/search_v7_all.out
python3 "$OLD/scripts/verify_farkas.py" cells/q5_L35/farkas_q5_L35.jsonl.gz \
    > cells/q5_L35/verify_farkas.out
python3 scripts/verify_sharp_ours.py cells/q5_L35/sharp_farkas_q5_L35.jsonl.gz \
    > cells/q5_L35/verify_sharp.out
python3 scripts/verify_sharp_ours.py cells/q5_L35/width_farkas_q5_L35.jsonl.gz \
    > cells/q5_L35/verify_width.out
python3 scripts/audit_q5_L35_fast.py | tee cells/q5_L35/audit_q5_L35.out

# Positive-control equivalence at depth q=6 (2,000 random q=6 semigroups).
OMP_NUM_THREADS=1 ./scripts/unpruned_search 6 cells/positive_random_q6.txt \
    > logs/posrand_q6_orig.out
./scripts/search_v7 6 cells/positive_random_q6.txt > logs/posrand_q6_v7.out
python3 scripts/check_positive.py logs/posrand_q6_orig.out logs/posrand_q6_v7.out

# Cell (6,36): exact search and exact certificate/partition audit.
./scripts/search_v7 6 cells/q6_L36/width_feasible_q6_L36.txt \
    > cells/q6_L36/search_v7_all.out
python3 "$OLD/scripts/verify_farkas.py" cells/q6_L36/farkas_q6_L36.jsonl.gz \
    > cells/q6_L36/verify_farkas.out
python3 scripts/verify_sharp_ours.py cells/q6_L36/sharp_farkas_q6_L36.jsonl.gz \
    > cells/q6_L36/verify_sharp.out
python3 scripts/verify_sharp_ours.py cells/q6_L36/width_farkas_q6_L36.jsonl.gz \
    > cells/q6_L36/verify_width.out
python3 scripts/audit_q6_L36_fast.py | tee cells/q6_L36/audit_q6_L36.out

# Cell (6,37): exact search and exact certificate/partition audit.
./scripts/search_v7 6 cells/q6_L37/width_feasible_q6_L37.txt \
    > cells/q6_L37/search_v7_all.out
python3 "$OLD/scripts/verify_farkas.py" cells/q6_L37/farkas_q6_L37.jsonl.gz \
    > cells/q6_L37/verify_farkas.out
python3 scripts/verify_sharp_ours.py cells/q6_L37/sharp_farkas_q6_L37.jsonl.gz \
    > cells/q6_L37/verify_sharp.out
python3 scripts/verify_sharp_ours.py cells/q6_L37/width_farkas_q6_L37.jsonl.gz \
    > cells/q6_L37/verify_width.out
python3 scripts/audit_q6_L37_fast.py | tee cells/q6_L37/audit_q6_L37.out
