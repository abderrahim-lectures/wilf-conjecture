#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_d5.py | tee verify_d5.log
python3 verify_d5.py > /dev/null
sha256sum verify_d5.py sg_core.py run.sh d5_certificate.json verify_d5.log > SHA256SUMS
echo "SHA256SUMS written"
cat SHA256SUMS
