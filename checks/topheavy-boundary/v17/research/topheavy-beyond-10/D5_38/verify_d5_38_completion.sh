#!/usr/bin/env bash
# Single exact reproduction/verification command for D5 (5,38) completion.
# Default: verify all saved artifacts, exact totals and package manifest.
# --rerun: first re-run the package's own saved-only exact verifier
#   (bash research/topheavy-beyond-9/D5_q5_L38/run_all.sh --saved-only),
#   then repeat every exact check.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
if [ "${1:-}" = "--rerun" ]; then
    bash "$REPO/research/topheavy-beyond-9/D5_q5_L38/run_all.sh" --saved-only \
        > "$HERE/logs/run_all_saved_only_rerun.log" 2>&1
    tail -20 "$HERE/logs/run_all_saved_only_rerun.log"
fi
python3 "$HERE/verify_d5_38_completion.py" | tee "$HERE/logs/verify_completion.log"
