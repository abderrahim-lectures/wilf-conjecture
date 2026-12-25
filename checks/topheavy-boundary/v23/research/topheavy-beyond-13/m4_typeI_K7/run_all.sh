#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "== PART I: Type-I q=4 n=16 residual 82 rows =="
bash stage1_typeI.sh
echo "== PART II: K=7 p4=26..36 extension =="
bash k7_ext/run_all.sh
echo "M4_ALL_CHECKS_PASSED"
