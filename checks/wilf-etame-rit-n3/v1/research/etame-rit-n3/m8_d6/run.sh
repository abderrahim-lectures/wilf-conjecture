#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_d6.py | tee output.txt
python3 - <<'PY'
import hashlib, pathlib, json
files = ["verify_d6.py", "report.md", "verify_output.json", "output.txt"]
lines = []
for name in files:
    p = pathlib.Path(name)
    if p.exists():
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        lines.append(f"{h}  {name}")
pathlib.Path("hashes.txt").write_text("\n".join(lines) + "\n")
print("WROTE hashes.txt")
for line in lines:
    print(line)
PY
