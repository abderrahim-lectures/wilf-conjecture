#!/usr/bin/env bash
# Single reproduction command for member m6 (swarm smxzjkzvg, direction d5):
# q=9 support-{1,2} profile (1,2,0^6) all-m exact minimum.
#
#   bash run_all.sh               # exact fast verification (saved certificates)
#   bash run_all.sh --recollect   # also re-run exact bad-strata collector (~40 s wall)
#   bash run_all.sh --c0          # also re-run exact alpha=0 cell scan (~25 s wall)
#   bash run_all.sh --cadglobal   # also re-run exact global CAD min (~95 s wall)
set -euo pipefail
cd "$(dirname "$0")"
python3 -u scripts/verify_q9p2.py "$@"
