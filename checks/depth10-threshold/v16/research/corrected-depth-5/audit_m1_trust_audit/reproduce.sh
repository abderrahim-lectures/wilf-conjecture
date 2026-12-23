#!/usr/bin/env bash
# Single reproduction command for member m1 (swarm smxz9sn7u), direction d8:
# independent exact trust-base audit of the accepted depth-4 computational
# artifacts (cap certs/table, Boolean table, Farey 148/113 package,
# support-{1,2} n=3 enumeration).  All arithmetic exact Python int/Fraction.
set -euo pipefail
cd "$(dirname "$0")"
for s in audit_cap.py audit_boolean.py audit_farey.py audit_enumerate.py audit_m6_claims.py; do
  echo "================ $s ================"
  python3 "$s"
done
echo "ALL M1 AUDIT CHECKS PASSED"
