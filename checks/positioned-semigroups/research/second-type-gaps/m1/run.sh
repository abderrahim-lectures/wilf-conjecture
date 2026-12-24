#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
cd "$ROOT"
python3 "$HERE/verify_d1.py" | tee "$HERE/verify_d1.out"
python3 - "$HERE/SHA256SUMS.json" <<'PY'
import hashlib, json, sys
from pathlib import Path
sumpath = Path(sys.argv[1]).resolve()
here = sumpath.parent
root = here.parents[2]
hashes = json.loads(sumpath.read_text())
bad = []
for name, h in sorted(hashes.items()):
    if name == "sources/almost-positioned-2026.txt":
        p = root / name
    elif name in ("ns_core.py", "verify_d1.py"):
        p = here / name
    else:
        p = here / "certificates" / name
    if not p.exists():
        bad.append((name, "missing"))
        continue
    got = hashlib.sha256(p.read_bytes()).hexdigest()
    if got != h:
        bad.append((name, got, h))
if bad:
    print("HASH_FAIL", bad)
    sys.exit(1)
print("HASH_OK", len(hashes))
PY
