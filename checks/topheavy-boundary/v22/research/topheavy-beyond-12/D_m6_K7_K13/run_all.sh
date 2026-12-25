#!/usr/bin/env bash
# Re-runnable exact verification for member m6 (swarm smy1s4cae, direction d6 / D9).
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS > k13_search/logs/run_manifest_check.log
echo "M6_MANIFEST_OK"
python3 k7/scripts/verify_p4_ext.py
python3 k13_search/scripts/verify_k13.py --write-cert
echo "M6_D9_RUN_ALL_PASSED"
