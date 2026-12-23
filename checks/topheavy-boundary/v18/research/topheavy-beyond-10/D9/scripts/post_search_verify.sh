#!/usr/bin/env bash
# After all 280 D9 shard logs exist: aggregate, run the exact D9 verifier
# --deep --require-complete, save logs, and verify regenerated row-list hashes.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
D9="$REPO/research/topheavy-beyond-9/D9"
LOGD="$HERE/logs"
mkdir -p "$LOGD"
{
  echo "=== aggregate_m37.py ==="
  python3 "$D9/scripts/aggregate_m37.py"
  echo "=== verify.py --deep --require-complete ==="
  python3 "$D9/scripts/verify.py" --deep --require-complete
  echo "=== run_all.sh --saved-only ==="
  bash "$D9/run_all.sh" --saved-only
} 2>&1 | tee "$LOGD/post_search_verify.log"
echo "POST_SEARCH_VERIFY_DONE"
