#!/usr/bin/env bash
# Single reproduction command for the large-second-generator exact checkers.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"
python3 research/large-second-generator/verify_s3_statements.py
python3 research/large-second-generator/verify_branch_split.py
python3 research/large-second-generator/verify_pruning_lemma.py
python3 research/large-second-generator/verify_sharpness.py
echo LSG_ALL_VERIFIERS_OK
