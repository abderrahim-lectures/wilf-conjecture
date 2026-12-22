#!/usr/bin/env bash
# Exact reproduction / audit for member m7 (swarm smxy17cya), direction d5:
# extended q=7..10 minimal-depth |L| frontiers.
#
# Usage:
#   bash .ultramath/smxy17cya/m7/run_all.sh           # audit saved lists + search logs
#   bash .ultramath/smxy17cya/m7/run_all.sh --full    # also rerun every exact search
# All computations use exact integer arithmetic (C++ int64/__int128, Python int);
# no floating point occurs in any certificate or verifier assertion.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
cd "$REPO"
M7="$HERE"

echo "[1/5] compiling exact helpers"
g++ -O3 -march=native -std=c++17 "$M7/enum_m7.cpp" -o "$M7/enum_m7"
g++ -O3 -march=native -std=c++17 "$M7/indep_enum_m7.cpp" -o "$M7/indep_enum_m7"
g++ -O3 -march=native -std=c++17 "$M7/indep_enum_fast.cpp" -o "$M7/indep_enum_fast"
g++ -O3 -march=native -std=c++17 "$M7/compare_multiset.cpp" -o "$M7/compare_multiset"
g++ -O3 -march=native -std=c++17 "$M7/verify_rows.cpp" -o "$M7/verify_rows"
g++ -O3 -march=native -std=c++17 -fopenmp "$M7/indep_search.cpp" -o "$M7/indep_search"

echo "[2/5] truncation-chain exact verifier (baseline identities)"
python3 "$M7/verify_truncation_m7.py" | tee "$M7/verify_truncation_m7.out"

echo "[3/5] exact searches (deterministic integer counts)"
CELLS="7:37 8:42 9:45 10:49 7:38 8:43 9:46 10:50 7:39 8:44 9:47 10:51 8:45 9:48 10:52"
if [ "${1:-}" = "--full" ]; then
  mkdir -p "$M7/search_logs"
  for spec in $CELLS; do
    q="${spec%%:*}"; L="${spec##*:}"
    "$M7/run_search_sharded.sh" "$q" "$M7/lists/sigs_q${q}_L${L}.txt" \
      "$M7/search_logs/search_q${q}_L${L}.out" 1000000 2 > /dev/null
    tail -n 1 "$M7/search_logs/search_q${q}_L${L}.out"
  done
else
  echo "  using saved exact search logs (run with --full to rerun all searches)"
fi

echo "[4/5] independent re-enumeration + row verifier + search-log audit"
python3 "$M7/audit_cells.py" | tee "$M7/audit_cells.stdout"

echo "[5/5] SHA-256 sums and exact check"
python3 "$M7/make_sha.py"
( cd "$M7" && sha256sum -c SHA256SUMS --quiet )
echo "ALL SMXY17CYA M7 CHECKS PASSED"
