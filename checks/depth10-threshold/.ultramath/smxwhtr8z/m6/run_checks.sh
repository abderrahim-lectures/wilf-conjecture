#!/usr/bin/env bash
# Single reproduction command for member m6 (swarm smxwhtr8z) certificates.
# Usage: bash run_checks.sh        # fast audit (compiles search, runs verify_all + coverage)
#        bash run_checks.sh full   # additionally regenerates signatures and reruns all searches
set -e
cd "$(dirname "$0")"
g++ -O3 -march=native -fopenmp -std=c++17 search_prim_q2.cpp -o search_prim_q2
echo "=== compile OK ==="
python3 verify_all.py | tee verify_all.out
python3 verify_m5_coverage.py | tee verify_m5_coverage.out
if [ "${1:-}" = "full" ]; then
  echo "=== full regeneration: signature lists ==="
  for qL in "5 18" "5 19" "5 20" "6 18" "6 19" "6 20" "6 21" "6 22" "6 23" "6 24" "6 25" "6 26"; do
    set -- $qL; python3 enum_q_Lgen.py "$1" "$2" >/dev/null
  done
  echo "=== full regeneration: searches (4 threads each) ==="
  OMP_NUM_THREADS=4 ./search_prim_q2 5 sigs_L18.txt > search_prim_L18.out
  OMP_NUM_THREADS=4 ./search_prim_q2 5 sigs_L19.txt > search_prim_L19.out
  python3 partition_sigs.py 5 sigs_L20.txt sigs_L20_part 3 --drop-m 30 >/dev/null
  for p in 0 1 2; do OMP_NUM_THREADS=4 ./search_prim_q2 5 sigs_L20_part${p}.txt > search_q5_L20_p${p}.out; done
  OMP_NUM_THREADS=4 ./search_prim_q2 5 sigs_L20_m30.txt > search_q5_L20_m30.out
  for L in 21 22 23 24 25; do OMP_NUM_THREADS=4 ./search_prim_q2 6 sigs_q6_L${L}.txt > search_q6_L${L}.out; done
  python3 partition_sigs.py 6 sigs_q6_L26.txt sigs_q6_L26_part 3 >/dev/null
  for p in 0 1 2; do OMP_NUM_THREADS=4 ./search_prim_q2 6 sigs_q6_L26_part${p}.txt > search_q6_L26_p${p}.out; done
  echo "=== full search complete; rerun audit ==="
  python3 verify_all.py | tee verify_all.out
fi
echo "=== reproduction checks finished ==="
