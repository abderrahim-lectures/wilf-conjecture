#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I verify_v3.py "$@"
