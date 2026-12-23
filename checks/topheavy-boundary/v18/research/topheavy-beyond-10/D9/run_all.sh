#!/usr/bin/env bash
# Single exact verification command for research/topheavy-beyond-10/D9
# (D4: D9 direct Kunz cell (q,m)=(10,37) regeneration + completion).
#   --saved-only : verify saved regeneration/row-verify/search artifacts and exact
#                  D9 verify.py --deep --require-complete (no 8.6 GB rehash by us;
#                  D9 verify.py still rehashes live shards when present).
#   --deep       : additionally live-rehash all 280 regenerated shards (8.6 GB)
#                  and check symlink placement, plus rerun controls on s_0205.
set -euo pipefail
cd "$(dirname "$0")"
MODE="${1:---saved-only}"
case "$MODE" in
  --saved-only|--deep) exec python3 scripts/verify_beyond10_d9.py "$MODE" ;;
  *) echo "usage: $0 [--saved-only|--deep]" >&2; exit 2 ;;
esac
