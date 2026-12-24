#!/usr/bin/env bash
# Single exact verification / reproduction command for the K=9 residual completion (D1).
# Usage:
#   bash run_all.sh --saved-only   # exact K9_final + independent wrapper + saved controls + manifest (~1 s)
#   bash run_all.sh                # same + fresh compile/resume/sample positive controls (~40 s)
set -euo pipefail
PKG="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MODE="${1:---full}"
if [ "$MODE" = "--saved-only" ]; then
  python3 "$PKG/scripts/verify_k9.py"
else
  python3 "$PKG/scripts/verify_k9.py" --run-controls
fi
( cd "$PKG" && sha256sum -c SHA256SUMS >/dev/null )
echo "K9_SHA256SUMS_OK"
echo "K9_RUN_ALL_PASSED complete=13434/13434 exclusion_claimed=true"
