#!/usr/bin/env bash
# Single exact verification / reproduction command for the exclusion of
# (q,|L|)=(6,40).  Default: compiles every binary from saved sources,
# regenerates the signature list (and prior controls) checking exact SHA-256,
# row-checks all 10,602,412 rows, re-verifies all exact Fraction LP/sharp/width
# certificates, reruns positive controls pruned vs unpruned, reruns the exact
# level-freezing search over all 49,631 width-feasible rows, reruns the full
# partition/hash audit, and checks SHA256SUMS.  `--saved-only` skips the
# re-enumeration, positive-control rerun and search rerun and still performs
# every saved-certificate, partition, audit and manifest check.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
SAVED_ONLY=0
if [[ "${1:-}" == "--saved-only" ]]; then SAVED_ONLY=1; fi
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
mkdir -p build

echo "== compile exact tools from saved sources =="
g++ -O2 -o build/enum_signatures_fast scripts/enum_signatures_fast.cpp
g++ -O2 -o build/verify_rows_q6 scripts/verify_rows_q6.cpp
g++ -O3 -fopenmp -o build/search_v7 scripts/search_v7.cpp
g++ -O3 -fopenmp -o build/unpruned_search scripts/indep_search.cpp

check_enum () {
  local L="$1" exp_sha="$2" exp_rows="$3"
  build/enum_signatures_fast 6 "$L" build/tmp_enum_"$L".txt >/dev/null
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

if [[ "$SAVED_ONLY" == "0" ]]; then
  echo "== enumerator positive controls (q=6, L=36,37) and regeneration (L=38,39,40) =="
  check_enum 36 56fe6551dcddf18016a647eceef147cae6884ffe064bdaa3ecefb87503cac998 2749240
  check_enum 37 58dd4962b85903eb753e38351b0639d2a6c62652e42f76b04996553ac900ab25 3929548
  check_enum 38 362bc539f2502b647157f4b873bb595195dab1092caea297dc87ae74bbfd7740 5526153
  check_enum 39 068a938c065ebdb4994e5308b8ee39e4f7d08e95f652623e92d5d5959e9825e4 7666385
  check_enum 40 7bfc90fa0a00d064725112efe1bbb8abc687099c67c58b5d9be2298d65a80f55 10602412
fi

echo "== independent row-level checks of (N1)-(N5)+criterion+depth bounds =="
build/verify_rows_q6 6 cells/q6_L40/sigs_q6_L40.txt 40 | tee build/verify_rows_q6_L40.out
grep -q 'verify_rows_q6 q=6 rows=10602412 bad=0' build/verify_rows_q6_L40.out

echo "== exact Fraction re-verification of all Farkas certificates =="
python3 scripts/verify_farkas.py cells/q6_L40/farkas_q6_L40.jsonl.gz | tee build/verify_farkas_L40.out
grep -q 'DONE checked=200324 bad=0' build/verify_farkas_L40.out

echo "== exact Fraction re-verification of sharp/width certificates =="
python3 scripts/verify_sharp_ours.py cells/q6_L40/sharp_farkas_q6_L40.jsonl.gz | tee build/verify_sharp_L40.out
python3 scripts/verify_sharp_ours.py cells/q6_L40/width_farkas_q6_L40.jsonl.gz | tee build/verify_width_L40.out
grep -q 'total=45280 bad=0' build/verify_sharp_L40.out
grep -q 'total=8675 bad=0' build/verify_width_L40.out

if [[ "$SAVED_ONLY" == "0" ]]; then
  echo "== positive controls: pruned search_v7 vs unpruned indep_search =="
  build/unpruned_search 5 cells/q6_L40/positive_small_q5.txt > build/pos_small_q5_unpruned.out
  build/search_v7 5 cells/q6_L40/positive_small_q5.txt > build/pos_small_q5_v7.out
  python3 scripts/check_positive_strict.py build/pos_small_q5_unpruned.out build/pos_small_q5_v7.out
  build/unpruned_search 5 cells/q6_L40/positive_random_q5.txt > build/pos_random_q5_unpruned.out
  build/search_v7 5 cells/q6_L40/positive_random_q5.txt > build/pos_random_q5_v7.out
  python3 scripts/check_positive_strict.py build/pos_random_q5_unpruned.out build/pos_random_q5_v7.out
  build/unpruned_search 6 cells/q6_L40/positive_random_q6.txt > build/pos_q6_unpruned.out
  build/search_v7 6 cells/q6_L40/positive_random_q6.txt > build/pos_q6_v7.out
  python3 scripts/check_positive_strict.py build/pos_q6_unpruned.out build/pos_q6_v7.out

  echo "== rerun exact level-freezing search over all width-feasible rows =="
  build/search_v7 6 cells/q6_L40/width_feasible_q6_L40.txt > build/search_rerun_L40.out
  python3 scripts/check_search_output.py 6 49631 253237099 \
    cells/q6_L40/search_v7_canonical.txt build/search_rerun_L40.out \
    5c8b04f194abaf6ee3f6f951adbded4a5896aa1ca9adf0bbdd246f8750eb3457
fi

echo "== full hash/partition/search-log audit =="
python3 scripts/audit_q6_L40.py | tee build/audit_q6_L40.out
grep -q Q6_L40_AUDIT_PASSED build/audit_q6_L40.out

echo "== SHA-256 manifest check =="
sha256sum -c SHA256SUMS | tee build/sha256sum_check.out

echo "D2_Q6_L40_ALL_CHECKS_PASSED"
