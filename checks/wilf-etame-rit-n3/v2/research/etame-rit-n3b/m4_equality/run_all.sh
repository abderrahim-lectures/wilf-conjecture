#!/usr/bin/env bash
# Coordinator reproduction command for the integrated m4 equality package.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d ./.rerun.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
python3 verify_m4_classification.py > "$tmp/run_output.txt"
diff <(grep -v 'elapsed' run_output.txt) <(grep -v 'elapsed' "$tmp/run_output.txt")
python3 verify_p_injectivity_extra.py > "$tmp/p_injectivity_extra_output.txt"
diff <(grep -v 'elapsed' p_injectivity_extra_output.txt) <(grep -v 'elapsed' "$tmp/p_injectivity_extra_output.txt")
echo "ALL M4 CLASSIFICATION CHECKS PASSED (integrated)"
