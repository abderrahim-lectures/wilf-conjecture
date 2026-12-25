#!/usr/bin/env bash
# Single exact verification / reproduction command for the exclusion of the
# minimal-depth top-heavy cell (q,|L|)=(6,42).
#
#   bash run_all.sh              # verify all saved artifacts (same as --saved-only)
#   bash run_all.sh --saved-only # compile, source-audit, row-verify all
#                                # 20,073,441 rows, re-check all 420,099 exact
#                                # Fraction certificates, run the full exact
#                                # partition/hash/chunk/search-log audit, check SHA256SUMS.
#   bash run_all.sh --full       # additionally: regenerate L=36..42 enumerations
#                                # against accepted/new SHAs, rerun the three
#                                # pruned-vs-unpruned positive controls, rerun the
#                                # search-split control, rebuild the merged search log
#                                # from part logs, and rerun the full audit.
#
# Expected final line: D6_Q6_L42_ALL_CHECKS_PASSED
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
MODE="${1:-}"
case "$MODE" in
  ""|--saved-only) FULL=0 ;;
  --full) FULL=1 ;;
  *) echo "usage: bash run_all.sh [--saved-only|--full]"; exit 2 ;;
esac
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
mkdir -p build

echo "== compile exact tools from saved sources =="
g++ -O2 -o build/enum_signatures_fast scripts/enum_signatures_fast.cpp
g++ -O2 -o build/verify_rows_q6 scripts/verify_rows_q6.cpp
g++ -O3 -fopenmp -o build/search_v7 scripts/search_v7.cpp
g++ -O3 -fopenmp -o build/unpruned_search scripts/indep_search.cpp

echo "== source/binary provenance audit =="
python3 scripts/audit_sources_L42.py > build/audit_sources.out
grep -q SOURCE_AUDIT_PASSED build/audit_sources.out
tail -1 build/audit_sources.out

check_enum () {
  local L="$1" exp_sha="$2" exp_rows="$3"
  build/enum_signatures_fast 6 "$L" build/tmp_enum_"$L".txt >/dev/null
  local got_sha got_rows
  got_sha=$(sha256sum build/tmp_enum_"$L".txt | awk '{print $1}')
  got_rows=$(wc -l < build/tmp_enum_"$L".txt)
  if [[ "$got_sha" != "$exp_sha" || "$got_rows" != "$exp_rows" ]]; then
    echo "ENUM_MISMATCH L=$L rows=$got_rows sha=$got_sha expected_rows=$exp_rows expected_sha=$exp_sha"
    exit 1
  fi
  echo "ENUM_OK q=6 L=$L rows=$got_rows sha256=$got_sha"
  rm -f build/tmp_enum_"$L".txt
}

if [[ "$FULL" == "1" ]]; then
  echo "== enumerator controls L=36..41 (accepted D2_q6_L40 / D6 SHAs) =="
  check_enum 36 56fe6551dcddf18016a647eceef147cae6884ffe064bdaa3ecefb87503cac998 2749240
  check_enum 37 58dd4962b85903eb753e38351b0639d2a6c62652e42f76b04996553ac900ab25 3929548
  check_enum 38 362bc539f2502b647157f4b873bb595195dab1092caea297dc87ae74bbfd7740 5526153
  check_enum 39 068a938c065ebdb4994e5308b8ee39e4f7d08e95f652623e92d5d5959e9825e4 7666385
  check_enum 40 7bfc90fa0a00d064725112efe1bbb8abc687099c67c58b5d9be2298d65a80f55 10602412
  check_enum 41 2cf0611527a1607510c317f1fd6ec7f8c141552bd2b170c39f25d272f6ea7408 14658266
  echo "== regenerate L=42 list and compare SHA =="
  check_enum 42 63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031 20073441
fi

echo "== independent row-level checks of (N1)-(N5)+criterion+depth bounds =="
build/verify_rows_q6 6 cells/q6_L42/sigs_q6_L42.txt 42 > build/verify_rows_q6.out
grep -q 'verify_rows_q6 q=6 rows=20073441 bad=0' build/verify_rows_q6.out
cat build/verify_rows_q6.out

echo "== exact Fraction re-verification of all Farkas certificates =="
python3 scripts/verify_farkas.py cells/q6_L42/farkas_q6_L42.jsonl.gz > build/verify_farkas.out
grep -q 'DONE checked=329917 bad=0' build/verify_farkas.out
tail -1 build/verify_farkas.out

echo "== exact Fraction re-verification of sharp/width certificates =="
python3 scripts/verify_sharp_ours.py cells/q6_L42/sharp_farkas_q6_L42.jsonl.gz > build/verify_sharp.out
python3 scripts/verify_sharp_ours.py cells/q6_L42/width_farkas_q6_L42.jsonl.gz > build/verify_width.out
grep -q 'ALL SHARP CERTS: total=75117 bad=0' build/verify_sharp.out
grep -q 'ALL SHARP CERTS: total=15065 bad=0' build/verify_width.out
tail -1 build/verify_sharp.out
tail -1 build/verify_width.out

if [[ "$FULL" == "1" ]]; then
  echo "== positive controls: pruned search_v7 vs unpruned indep_search =="
  build/unpruned_search 5 cells/q6_L42/positive_small_q5.txt > build/pos_small_q5_unpruned.out
  build/search_v7 5 cells/q6_L42/positive_small_q5.txt > build/pos_small_q5_v7.out
  python3 scripts/check_positive_strict.py build/pos_small_q5_unpruned.out build/pos_small_q5_v7.out
  build/unpruned_search 5 cells/q6_L42/positive_random_q5.txt > build/pos_random_q5_unpruned.out
  build/search_v7 5 cells/q6_L42/positive_random_q5.txt > build/pos_random_q5_v7.out
  python3 scripts/check_positive_strict.py build/pos_random_q5_unpruned.out build/pos_random_q5_v7.out
  build/unpruned_search 6 cells/q6_L42/positive_random_q6.txt > build/pos_q6_unpruned.out
  build/search_v7 6 cells/q6_L42/positive_random_q6.txt > build/pos_q6_v7.out
  python3 scripts/check_positive_strict.py build/pos_q6_unpruned.out build/pos_q6_v7.out

  echo "== search-split control (400 rows, halves vs single) =="
  python3 scripts/check_search_split_control.py 6 build/search_v7 cells/q6_L42/width_feasible_q6_L42.txt 400

  echo "== rebuild merged search log from part logs (exact reindexing) =="
  python3 scripts/merge_search_parts.py > build/merge_search_rerun.out
  grep -q 'MERGE_SEARCH_OK rows=88664 nodes=926330914' build/merge_search_rerun.out
  tail -3 build/merge_search_rerun.out
fi

echo "== full hash/partition/chunk/search-log audit =="
python3 scripts/audit_q6_L42.py > build/audit_q6_L42.out
grep -q Q6_L42_AUDIT_PASSED build/audit_q6_L42.out
tail -10 build/audit_q6_L42.out

echo "== SHA-256 manifest check =="
sha256sum -c SHA256SUMS > build/sha256sum_check.out
tail -3 build/sha256sum_check.out

echo "D6_Q6_L42_ALL_CHECKS_PASSED"
