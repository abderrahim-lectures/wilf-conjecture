#!/usr/bin/env bash
# Single exact reproduction command for the independent D4 audit of the
# minimal-depth top-heavy cell (q,|L|)=(6,42), member m6 of swarm smy29yzus.
#
#   bash run_all.sh
#
# Compiles the four exact C++ tools from the saved m7 sources into ./build/,
# verifies source/binary provenance, checks the 251-file m7 SHA256SUMS
# manifest, re-verifies all 20,073,441 rows with both the accepted C++ verifier
# and an independent Python verifier, re-verifies all 420,099 exact Fraction
# Farkas certificates with both the saved m7 verifiers and an independent
# exact verifier, audits every key/row/chunk/search-log partition and hash,
# and reruns all controls (enumerator byte-identity L=36..42, pruned-vs-unpruned
# positive controls, search split/sample controls, 1,009 actual-row unpruned
# control, and negative tamper controls).
#
# Expected final line: D4_Q6_L42_INDEP_ALL_CHECKS_PASSED
# Writes only inside this directory (build/, logs/, work/); m7 is read-only.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
M7="$REPO/.ultramath/smy1s4cae/m7"
CELL="$M7/cells/q6_L42"
cd "$HERE"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
mkdir -p build logs saved/m7 work
rm -f work/*

req () { # req <file> <fixed-substring>
  if ! grep -qF -- "$2" "$1"; then
    echo "MISSING EXPRESSION in $1: $2" >&2
    exit 1
  fi
}

echo "== compile exact tools from saved m7 sources =="
g++ -O2 -o build/enum_signatures_fast "$M7/scripts/enum_signatures_fast.cpp"
g++ -O2 -o build/verify_rows_q6 "$M7/scripts/verify_rows_q6.cpp"
g++ -O3 -fopenmp -o build/search_v7 "$M7/scripts/search_v7.cpp"
g++ -O3 -fopenmp -o build/unpruned_search "$M7/scripts/indep_search.cpp"

echo "== provenance + m7 manifest =="
python3 scripts/provenance_indep.py > logs/provenance_indep.out 2>&1
req logs/provenance_indep.out PROVENANCE_INDEP_PASSED
(cd "$M7" && sha256sum -c SHA256SUMS) > logs/m7_manifest_check.out 2>&1
if grep -v ': OK$' logs/m7_manifest_check.out | grep -q .; then
  echo "m7 manifest failure" >&2; exit 1
fi
echo "m7 manifest OK ($(wc -l < logs/m7_manifest_check.out) files)"

echo "== stage 1: row lists and m7 certificate verifiers (2 parallel jobs) =="
(
  build/verify_rows_q6 6 "$CELL/sigs_q6_L42.txt" 42 > logs/verify_rows_q6_m7.out 2>&1
  python3 "$M7/scripts/verify_farkas.py" "$CELL/farkas_q6_L42.jsonl.gz" > logs/verify_farkas_m7.out 2>&1
  python3 "$M7/scripts/verify_sharp_ours.py" "$CELL/sharp_farkas_q6_L42.jsonl.gz" > logs/verify_sharp_m7.out 2>&1
  python3 "$M7/scripts/verify_sharp_ours.py" "$CELL/width_farkas_q6_L42.jsonl.gz" > logs/verify_width_m7.out 2>&1
) & P1=$!
(
  python3 scripts/verify_rows_indep.py "$CELL/sigs_q6_L42.txt" 6 42 > logs/verify_rows_indep.out 2>&1
) & P2=$!
wait $P1
wait $P2
req logs/verify_rows_q6_m7.out 'verify_rows_q6 q=6 rows=20073441 bad=0'
req logs/verify_rows_indep.out 'rows=20073441 bad=0'
req logs/verify_farkas_m7.out 'DONE checked=329917 bad=0'
req logs/verify_sharp_m7.out 'ALL SHARP CERTS: total=75117 bad=0'
req logs/verify_width_m7.out 'ALL SHARP CERTS: total=15065 bad=0'
echo "stage 1 OK"

echo "== stage 2: independent certificate verifiers + enumerator controls (2 parallel jobs) =="
(
  python3 scripts/verify_certs_indep.py coarse "$CELL/farkas_q6_L42.jsonl.gz" "$CELL/sigs_q6_L42.txt" > logs/verify_coarse_indep.out 2>&1
) & P1=$!
(
  python3 scripts/verify_certs_indep.py sharp "$CELL/sharp_farkas_q6_L42.jsonl.gz" "$CELL/sigs_q6_L42_lp_surv.txt" > logs/verify_sharp_indep.out 2>&1
  python3 scripts/verify_certs_indep.py width "$CELL/width_farkas_q6_L42.jsonl.gz" "$CELL/sigs_q6_L42_lp_surv.txt" > logs/verify_width_indep.out 2>&1
  : > logs/enum_controls_indep.out
  check_enum () {
    local L="$1" EXP_SHA="$2" EXP_ROWS="$3"
    build/enum_signatures_fast 6 "$L" "work/tmp_enum_$L.txt" > /dev/null
    local GOT_SHA GOT_ROWS
    GOT_SHA=$(sha256sum "work/tmp_enum_$L.txt" | awk '{print $1}')
    GOT_ROWS=$(wc -l < "work/tmp_enum_$L.txt")
    rm -f "work/tmp_enum_$L.txt"
    if [[ "$GOT_SHA" != "$EXP_SHA" || "$GOT_ROWS" != "$EXP_ROWS" ]]; then
      echo "ENUM_MISMATCH q=6 L=$L rows=$GOT_ROWS sha=$GOT_SHA" >> logs/enum_controls_indep.out
      exit 1
    fi
    echo "ENUM_OK q=6 L=$L rows=$GOT_ROWS sha256=$GOT_SHA" >> logs/enum_controls_indep.out
  }
  check_enum 36 56fe6551dcddf18016a647eceef147cae6884ffe064bdaa3ecefb87503cac998 2749240
  check_enum 37 58dd4962b85903eb753e38351b0639d2a6c62652e42f76b04996553ac900ab25 3929548
  check_enum 38 362bc539f2502b647157f4b873bb595195dab1092caea297dc87ae74bbfd7740 5526153
  check_enum 39 068a938c065ebdb4994e5308b8ee39e4f7d08e95f652623e92d5d5959e9825e4 7666385
  check_enum 40 7bfc90fa0a00d064725112efe1bbb8abc687099c67c58b5d9be2298d65a80f55 10602412
  check_enum 41 2cf0611527a1607510c317f1fd6ec7f8c141552bd2b170c39f25d272f6ea7408 14658266
  check_enum 42 63140b379505f2504c4be3b283984383600d595dbdaafeaa223ad8965159e031 20073441
) & P2=$!
wait $P1
wait $P2
req logs/verify_coarse_indep.out 'DONE mode=coarse checked=329917 bad=0 dup=0 foreign=0 unique=329917'
req logs/verify_sharp_indep.out 'DONE mode=sharp checked=75117 bad=0 dup=0 foreign=0 unique=75117'
req logs/verify_width_indep.out 'DONE mode=width checked=15065 bad=0 dup=0 foreign=0 unique=15065'
[[ "$(grep -c '^ENUM_OK' logs/enum_controls_indep.out)" == "7" ]]
echo "stage 2 OK"

echo "== stage 3: independent audit + controls + m7 audit (2 parallel jobs) =="
(
  python3 scripts/audit_indep.py > logs/audit_indep.out 2>&1
  python3 scripts/negative_controls_indep.py > logs/negative_controls_indep.out 2>&1
  python3 scripts/controls_indep.py > logs/controls_indep.out 2>&1
  python3 scripts/actual_rows_unpruned_control.py > logs/actual_rows_unpruned_control.out 2>&1
) & P1=$!
(
  python3 "$M7/scripts/audit_q6_L42.py" > logs/audit_q6_L42_m7.out 2>&1
) & P2=$!
wait $P1
wait $P2
req logs/audit_indep.out AUDIT_INDEP_PASSED
req logs/audit_q6_L42_m7.out Q6_L42_AUDIT_PASSED
req logs/negative_controls_indep.out NEGATIVE_CONTROLS_INDEP_PASSED
req logs/controls_indep.out CONTROLS_INDEP_PASSED
req logs/actual_rows_unpruned_control.out ACTUAL_ROWS_UNPRUNED_CONTROL_PASSED
echo "stage 3 OK"

rm -f work/*
echo "== package manifest =="
sha256sum -c SHA256SUMS > logs/package_manifest_check.out 2>&1
if grep -v ': OK$' logs/package_manifest_check.out | grep -q .; then
  echo "package manifest failure" >&2; exit 1
fi
tail -1 logs/package_manifest_check.out
echo "D4_Q6_L42_INDEP_ALL_CHECKS_PASSED"
