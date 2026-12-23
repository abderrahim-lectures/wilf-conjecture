#!/usr/bin/env bash
# Single reproduction command for member m5 (swarm smxz9sn7u, direction C).
# Default: fast exact verification using saved exact certificates (~8 s).
# Optional flags:
#   bash run_all.sh --collect   also re-runs the 28-bad-strata collector (~12 min, 4 procs)
#   bash run_all.sh --cad       also re-runs the exact q=9 profile-0 CAD (~22 min, 1 core)
#   bash run_all.sh --full      both of the above
set -euo pipefail
cd "$(dirname "$0")"
MODE="${1:-fast}"
if [ "$MODE" = "--collect" ] || [ "$MODE" = "--full" ]; then
  echo "=== re-running bad-strata collector (q=9 profile 0, rho=1..5) ==="
  python3 -u scripts/collect_bad_q9.py > logs/collect_bad_q9.out 2>&1
  tail -2 logs/collect_bad_q9.out
fi
if [ "$MODE" = "--cad" ] || [ "$MODE" = "--full" ]; then
  echo "=== re-running exact CAD query certificate q=9 profile 0 ==="
  python3 -u scripts/run_exact_cad_q9.py > logs/exact_q9_p0_run.log 2>&1
  tail -2 logs/exact_q9_p0_run.log
fi
echo "=== exact verification ==="
python3 -u scripts/verify_solution.py
