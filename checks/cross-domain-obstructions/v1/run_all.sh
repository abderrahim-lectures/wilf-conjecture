#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash research/cross-domain-connections/m3-semimodules/run.sh
bash research/cross-domain-connections/m5-kunz-polytope/run.sh
bash research/cross-domain-connections/hilbert-functions-m4/run.sh
bash research/cross-domain-connections/tree-transforms-m7/run.sh
bash research/cross-domain-connections/sumset-levels-m6/run.sh
bash research/cross-domain-connections/audit-m8/run_all.sh
bash research/cross-domain-connections/good-semigroups/run.sh
bash research/cross-domain-connections/m1-divsets-graph/run.sh
