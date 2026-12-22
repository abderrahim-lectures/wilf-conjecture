#!/usr/bin/env bash
# Single exact verification / reproduction command for the exclusion of
# (q,|L|)=(6,38) and (6,39).  Compiles every binary from its saved source,
# regenerates both signature lists and checks their SHA-256, checks all rows,
# re-verifies every exact Farkas/sharp/width certificate in exact Fraction
# arithmetic, reruns positive controls, reruns both exact level-freezing
# searches, reruns the full partition/hash audits, and checks SHA256SUMS.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
mkdir -p build

echo "== compile exact tools from saved sources =="
g++ -O2 -o build/enum_signatures_fast scripts/enum_signatures_fast.cpp
g++ -O2 -o build/verify_rows_q6 scripts/verify_rows_q6.cpp
g++ -O3 -fopenmp -o build/search_v7 scripts/search_v7.cpp
g++ -O3 -fopenmp -o build/unpruned_search scripts/indep_search.cpp

echo "== enumerator positive controls (q=6, L=36,37) and regeneration (L=38,39) =="
check_enum () {
  local L="$1" exp_sha="$2" exp_rows="$3"
  build/enum_signatures_fast 6 "$L" build/tmp_enum_"$L".txt
  local got_sha got_rows
  got_sha=$(sha256sum build/tmp_enum_"$L".txt | awk '{print $1}')
  got_rows=$(wc -l < build/tmp_enum_"$L".txt)
  if [[ "$got_sha" != "$exp_sha" || "$got_rows" != "$exp_rows" ]]; then
    echo "ENUM_MISMATCH L=$L got_rows=$got_rows got_sha=$got_sha expected_rows=$exp_rows expected_sha=$exp_sha"
    exit 1
  fi
  echo "ENUM_OK q=6 L=$L rows=$got_rows sha256=$got_sha"
  rm -f build/tmp_enum_"$L".txt
}
check_enum 36 56fe6551dcddf18016a647eceef147cae6884ffe064bdaa3ecefb87503cac998 2749240
check_enum 37 58dd4962b85903eb753e38351b0639d2a6c62652e42f76b04996553ac900ab25 3929548
check_enum 38 362bc539f2502b647157f4b873bb595195dab1092caea297dc87ae74bbfd7740 5526153
check_enum 39 068a938c065ebdb4994e5308b8ee39e4f7d08e95f652623e92d5d5959e9825e4 7666385

echo "== independent row-level checks of (N1)-(N5)+criterion+depth bounds =="
build/verify_rows_q6 6 cells/q6_L38/sigs_q6_L38.txt 38
build/verify_rows_q6 6 cells/q6_L39/sigs_q6_L39.txt 39

echo "== exact Fraction re-verification of all Farkas certificates =="
python3 scripts/verify_farkas.py cells/q6_L38/farkas_q6_L38.jsonl.gz | tee build/verify_farkas_L38.out
python3 scripts/verify_farkas.py cells/q6_L39/farkas_q6_L39.jsonl.gz | tee build/verify_farkas_L39.out
grep -q 'DONE checked=118917 bad=0' build/verify_farkas_L38.out
grep -q 'DONE checked=154838 bad=0' build/verify_farkas_L39.out

echo "== exact Fraction re-verification of sharp/width certificates =="
python3 scripts/verify_sharp_ours.py cells/q6_L38/sharp_farkas_q6_L38.jsonl.gz | tee build/verify_sharp_L38.out
python3 scripts/verify_sharp_ours.py cells/q6_L38/width_farkas_q6_L38.jsonl.gz | tee build/verify_width_L38.out
python3 scripts/verify_sharp_ours.py cells/q6_L39/sharp_farkas_q6_L39.jsonl.gz | tee build/verify_sharp_L39.out
python3 scripts/verify_sharp_ours.py cells/q6_L39/width_farkas_q6_L39.jsonl.gz | tee build/verify_width_L39.out
grep -q 'total=26162 bad=0' build/verify_sharp_L38.out
grep -q 'total=4901 bad=0' build/verify_width_L38.out
grep -q 'total=34604 bad=0' build/verify_sharp_L39.out
grep -q 'total=6471 bad=0' build/verify_width_L39.out

echo "== positive controls: pruned search_v7 vs unpruned indep_search =="
build/unpruned_search 5 cells/q6_L38/positive_small_q5.txt > build/pos_small_q5_unpruned.out
build/search_v7 5 cells/q6_L38/positive_small_q5.txt > build/pos_small_q5_v7.out
python3 scripts/check_positive_strict.py build/pos_small_q5_unpruned.out build/pos_small_q5_v7.out
build/unpruned_search 5 cells/q6_L38/positive_random_q5.txt > build/pos_random_q5_unpruned.out
build/search_v7 5 cells/q6_L38/positive_random_q5.txt > build/pos_random_q5_v7.out
python3 scripts/check_positive_strict.py build/pos_random_q5_unpruned.out build/pos_random_q5_v7.out
build/unpruned_search 6 cells/q6_L38/positive_random_q6.txt > build/pos_q6_unpruned.out
build/search_v7 6 cells/q6_L38/positive_random_q6.txt > build/pos_q6_v7.out
python3 scripts/check_positive_strict.py build/pos_q6_unpruned.out build/pos_q6_v7.out

echo "== rerun exact level-freezing searches over all width-feasible rows =="
build/search_v7 6 cells/q6_L38/width_feasible_q6_L38.txt > build/search_rerun_L38.out
python3 scripts/check_search_output.py 6 27362 73255878 \
  cells/q6_L38/search_v7_canonical.txt build/search_rerun_L38.out \
  bc58178df1a9dd7ead3df1abe0e1a0aedaa2927b14df8f10320cc3d7e3c6cfd0
build/search_v7 6 cells/q6_L39/width_feasible_q6_L39.txt > build/search_rerun_L39.out
python3 scripts/check_search_output.py 6 36962 133483454 \
  cells/q6_L39/search_v7_canonical.txt build/search_rerun_L39.out \
  7ceac2031f08f22a9959689dc5a514c1430e28469b09c8f2bdc7ddf535dadd28

echo "== full hash/partition/search-log audits =="
python3 scripts/audit_q6_L38.py | tee build/audit_q6_L38.out
python3 scripts/audit_q6_L39.py | tee build/audit_q6_L39.out
grep -q Q6_L38_AUDIT_PASSED build/audit_q6_L38.out
grep -q Q6_L39_AUDIT_PASSED build/audit_q6_L39.out

echo "== SHA-256 manifest check =="
sha256sum -c SHA256SUMS | tee build/sha256sum_check.out

echo "D3_Q6_L38_L39_ALL_CHECKS_PASSED"
