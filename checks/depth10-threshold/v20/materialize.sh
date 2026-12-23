#!/usr/bin/env bash
# Decompress the inherited v2 depth-28 certificate used by the m3 and m4 verifiers.
set -euo pipefail
cd "$(dirname "$0")"
gz="research/corrected-depth-6/depth28/certs/q28_residual_v2.jsonl.gz"
raw="${gz%.gz}"
if [ ! -f "$raw" ]; then gunzip -k "$gz"; fi
echo "certificate file decompressed"
