#!/usr/bin/env bash
# Single reproduction/verification command for the engine-correctness audit.
#   --saved-only (default): verify saved logs + SHA256SUMS (fast)
#   --full: rebuild fresh binaries and rerun all reference/production controls
set -euo pipefail
cd "$(dirname "$0")"
MODE="${1:---saved-only}"
python3 verify_engine_audit.py "$MODE"
if [ "$MODE" = "--saved-only" ] && [ -f SHA256SUMS ]; then
    sha256sum -c SHA256SUMS --quiet
    echo "ENGINE_AUDIT_MANIFEST_OK"
fi
