#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 audit_exact_only.py
python3 verify_ae2g.py
sha256sum -c SHA256SUMS
