#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
run() {
  local s="$1"
  python3 scripts/gen_farkas.py "cells/q5_L37/shard_q5_L37_${s}.txt" 5 \
    "cells/q5_L37/farkas_q5_L37_s${s}.jsonl.gz" \
    "cells/q5_L37/survkeys_q5_L37_s${s}.jsonl" \
    > "cells/q5_L37/gen_farkas_s${s}.log" 2>&1
  echo "$?" > "cells/q5_L37/gen_farkas_s${s}.status"
}
date -u +%H:%M:%S
run 1 & p1=$!
run 2 & p2=$!
wait "$p1"
wait "$p2"
run 3
date -u +%H:%M:%S
echo ALL_GEN_DONE
