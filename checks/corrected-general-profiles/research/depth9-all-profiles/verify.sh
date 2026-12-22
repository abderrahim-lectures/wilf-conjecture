#!/bin/sh
# Reproduce all q=9 depth-nine exact verification checks from the project root.
set -e
cd "$(dirname "$0")/../.."
python3 research/depth9-all-profiles/verify_all.py --procs 16
python3 research/depth9-all-profiles/verify_independent.py --procs 16
(cd .ultramath/smxw5r45s/m2 && python3 verify_q9_conc.py)
lean research/depth9-all-profiles/lean/Depth9Certificates.lean
