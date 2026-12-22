#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
cd "$ROOT"
python3 research/easy-axiom-2/m7/verify_node1_axiom_resolution.py
python3 research/easy-axiom-2/m7/verify_implications.py
