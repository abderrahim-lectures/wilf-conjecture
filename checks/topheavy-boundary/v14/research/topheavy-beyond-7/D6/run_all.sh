#!/usr/bin/env bash
set -euo pipefail

PKG="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MODE="${1:---verify}"
CXX="${CXX:-g++}"
BUILD="$PKG/.build"
mkdir -p "$BUILD"

echo "== D6: K=9 nonforced signatures =="
echo "PKG=$PKG MODE=$MODE"

# 1. Compile exact C++ tools (exact integer arithmetic only)
$CXX -O3 -std=c++17 -o "$BUILD/search_k9_gen" "$PKG/scripts/search_k9_gen.cpp"
$CXX -O3 -std=c++17 -o "$BUILD/brute_enum" "$PKG/scripts/brute_enum.cpp"
$CXX -O3 -std=c++17 -o "$BUILD/brute_enum_rep" "$PKG/scripts/brute_enum_rep.cpp"
$CXX -O3 -std=c++17 -o "$BUILD/search_k_inherited" "$PKG/scripts/search_k_inherited.cpp"

# 2. Independently regenerate the exact reduction and require byte identity
REGEN="$BUILD/data_regen"
rm -rf "$REGEN"
mkdir -p "$REGEN"
python3 "$PKG/scripts/make_reduction.py" "$REGEN" > "$BUILD/make_reduction.out"
for f in nonforced_signatures.txt cases_genD3R.txt allowed_genD3R.txt \
         cases_p4ge1.txt allowed_p4ge1.txt reduction_summary.json; do
  cmp "$PKG/data/$f" "$REGEN/$f"
done
echo "[regen] canonical reduction reproduced byte-identically"

# 3. Saved-data and saved-search verifier
python3 "$PKG/scripts/verify_all.py"

# 4. Positive controls: exhaustive brute force, tight actual semigroups,
#    and cross-checks against the independently compiled inherited search_k
python3 "$PKG/scripts/run_controls.py" "$BUILD"

# 5. Optional full rerun of the complete p4>=1 exact search (395 cases)
if [ "$MODE" = "--full" ]; then
  rm -f "$BUILD/p4ge1_rerun.txt"
  "$BUILD/search_k9_gen" --batch "$PKG/data/cases_p4ge1.txt" \
      "$PKG/data/allowed_p4ge1.txt" "$BUILD/p4ge1_rerun.txt" 0 1 100000000 \
      2> "$BUILD/p4ge1_rerun.stderr"
  cmp "$PKG/outputs/p4ge1_search.txt" "$BUILD/p4ge1_rerun.txt"
  echo "[full] p4>=1 exact search rerun byte-identical"
fi

# 6. SHA-256 manifest
( cd "$PKG" && sha256sum -c SHA256SUMS )
echo "D6_ALL_CHECKS_PASSED"
