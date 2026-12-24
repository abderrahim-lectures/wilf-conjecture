#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
cd "$ROOT"

echo "== m1 D1 dictionary/source verifier =="
bash research/second-type-gaps/m1/run.sh

echo "== m4 D7 necessary conditions verifier =="
bash research/second-type-gaps/m4/run_all.sh

echo "== m6 hypothesis matrix verifier =="
bash research/second-type-gaps/m6/run.sh

echo "== d5 (m5) affine bounds verifier =="
bash research/second-type-gaps/d5/run.sh

echo "== coordinator independent enumeration (genus <= 10) =="
python3 research/second-type-gaps/coordinator/coord_verify.py

echo "== coordinator positioned theorem verifier (genus <= 14) =="
python3 research/second-type-gaps/coordinator/positioned_verify.py

echo "== SHA-256 manifest =="
python3 - "$HERE/SHA256SUMS" <<'PY'
import hashlib, sys
from pathlib import Path
root=Path.cwd(); mp=Path(sys.argv[1])
bad=[]
for line in mp.read_text().splitlines():
    if not line.strip(): continue
    h,name=line.split(None,1); name=name.strip()
    p=root/name
    if not p.exists(): bad.append((name,'missing')); continue
    got=hashlib.sha256(p.read_bytes()).hexdigest()
    if got!=h: bad.append((name,got,h))
if bad:
    print('MANIFEST_FAIL', bad); raise SystemExit(1)
print('MANIFEST_OK')
PY
echo "SECOND_TYPE_GAPS_RUN_ALL_OK"
