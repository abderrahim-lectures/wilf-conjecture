#!/usr/bin/env bash
# Single reproduction command for results/topheavy-beyond-13.md.
#
#   bash research/topheavy-beyond-13/run_all.sh --saved-only
#
# --saved-only (default): runs every exact saved verifier and package manifest
#   check (~6 min, dominated by m2 deep row hashing and m1 row rescan).
# --full: additionally re-runs the full independent m6 audit of (q,|L|)=(6,42)
#   (removes nothing; writes only under m6_q6_L42_audit/logs and work).
#
# Every verifier uses exact Python int / fractions.Fraction, exact C++ integer
# arithmetic and SHA-256 only.  No floating point is used in any check.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
mkdir -p logs
export PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1

MODE="saved-only"
for arg in "$@"; do
    case "$arg" in
        --saved-only) MODE="saved-only" ;;
        --full) MODE="full" ;;
        *) echo "usage: $0 [--saved-only|--full]" >&2; exit 2 ;;
    esac
done

need () { # need <file> <fixed-substring>
    if ! grep -qF -- "$2" "$1"; then
        echo "MISSING REQUIRED MARKER in $1: $2" >&2
        exit 1
    fi
}

echo "== 0. component package manifests =="
( cd m1_uniform_inequalities && sha256sum -c SHA256SUMS --quiet )
( cd m2_m39 && sha256sum -c SHA256SUMS --quiet )
( cd m4_typeI_K7 && sha256sum -c SHA256SUMS.txt --quiet )
( cd m6_q6_L42_audit && sha256sum -c SHA256SUMS --quiet )
sha256sum -c <<'SUMS'
494ac0e8244ea5e775a40b583b5e49a4edae9f17c64f63b55582f4c51f69ab02  m6_q6_L42_audit/logs/audit_indep.out
ca9fd576b9afca5f3f40438361a2877b6e13e6cba634fd5ce6f496a0bda97f9c  m6_q6_L42_audit/logs/run_all.out
SUMS
echo "MANIFESTS_OK"

echo "== 1. K=12 forced-both updated exact wall =="
( cd K12_forced_update && python3 verify_k12_forced_update.py > ../logs/k12_forced.out 2>&1 )
need logs/k12_forced.out "8f200f7717421ec27ba9b278958d61b299e1c5b40464b0ddb36c7054a3b6471a"
echo "K12_FORCED_OK"

echo "== 2. m1 uniform Macaulay inequalities I3/I4/I5 =="
( cd m1_uniform_inequalities && python3 src/verify_all.py > ../logs/m1_verify_all.out 2>&1 )
need logs/m1_verify_all.out "M1_UNIFORM_INEQUALITIES_PASSED"
echo "M1_OK"

echo "== 3. m2 direct Kunz m=39 (q=7,8 complete; q=9 partial wall) =="
( cd m2_m39 && python3 scripts/verify_all.py > ../logs/m2_verify_all.out 2>&1 )
need logs/m2_verify_all.out "D2_M39_Q789_VERIFY_ALL_PASS"
echo "M2_OK"

echo "== 4. m3 complete exclusion of (q,|L|)=(5,39) =="
( cd m3_q5_L39 && bash run_all.sh --saved-only > ../logs/m3_saved_only.out 2>&1 )
need logs/m3_saved_only.out "D3_Q5_L39_VERIFY_PASSED"
need logs/m3_saved_only.out "D3_RUN_ALL_PASSED"
echo "M3_OK"

echo "== 5. m4 Type-I q=4 n=16 exclusion and K=7 p4=6..36 wall =="
( cd m4_typeI_K7 && bash run_all.sh > ../logs/m4_run_all.out 2>&1 )
need logs/m4_run_all.out "M4_ALL_CHECKS_PASSED"
echo "M4_OK"

echo "== 6. m6 independent audit of (q,|L|)=(6,42) =="
if [ "$MODE" = "full" ]; then
    ( cd m6_q6_L42_audit && bash run_all.sh > ../logs/m6_run_all.out 2>&1 )
    need logs/m6_run_all.out "D4_Q6_L42_INDEP_ALL_CHECKS_PASSED"
else
    need m6_q6_L42_audit/logs/audit_indep.out "AUDIT AUDIT_INDEP_PASSED"
    need m6_q6_L42_audit/logs/run_all.out "D4_Q6_L42_INDEP_ALL_CHECKS_PASSED"
fi
echo "M6_AUDIT_OK"

echo "== 7. m5 q=10 m=38 updated exact partial wall =="
( cd m5_q10_m38 && python3 verify_d1.py --fast --write-cert --cert-path coord_cert_fast.json > ../logs/m5_verify_fast.out 2>&1 )
need logs/m5_verify_fast.out "VERIFY_D1_SAVED_AUDIT_PASS_PARTIAL_WALL"
need logs/m5_verify_fast.out "completed_shards=307"
echo "M5_WALL_OK"

echo "== 8. m7 K=12 non-forced updated exact partial wall =="
( cd m7_K12_nonforced/K12_nonforced_resume && python3 myaudit/verify_k12n_wall.py --mode updated --pins myaudit/pins_updated.json > ../../logs/m7_k12n_wall.out 2>&1 )
need logs/m7_k12n_wall.out "VERIFY_K12N_WALL_PASSED mode=updated"
need logs/m7_k12n_wall.out "699631c4576a65a3997e01a8a2e0c38fe42e0dd133f95abe81ccaaddb18868b0"
echo "M7_WALL_OK"

echo "== 9. q=4 |L|=40 residual search state (complete or exact partial wall) =="
python3 "$HERE/q4_L40_complete/verify_q4_l40.py" > logs/q4_l40.out 2>&1
if grep -qF "Q4_L40_COMPLETE_SEARCH" logs/q4_l40.out; then
    cat logs/q4_l40.out
    echo "Q4_L40_STATUS=COMPLETE"
elif grep -qF "Q4_L40_PARTIAL_WALL" logs/q4_l40.out; then
    cat logs/q4_l40.out
    echo "Q4_L40_STATUS=PARTIAL_WALL"
else
    echo "q4 L40 verifier did not emit complete or pinned partial wall" >&2
    cat logs/q4_l40.out >&2
    exit 1
fi
echo "Q4_L40_OK"

echo "== 10. m8 q=4 |L|=40 reduction-chain pins and residual state =="
( cd m8_q4_L40_K12 && python3 verify_d8.py --skip-slow > ../logs/m8_verify_d8_quick.out 2>&1 )
need logs/m8_verify_d8_quick.out "D8_Q4_L40_"
echo "M8_Q4_OK"

echo "BEYOND13_RUN_ALL_PASSED ($MODE)"
