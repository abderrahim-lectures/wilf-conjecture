#!/usr/bin/env python3
"""Write SHA256SUMS for every file in the D7 package except SHA256SUMS itself,
.build/, and __pycache__/."""
import hashlib, os

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SKIP_NAMES = {"SHA256SUMS"}
SKIP_DIRS = {".build", "__pycache__"}

def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def main():
    rows = []
    for root, dirs, files in os.walk(HERE):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for name in sorted(files):
            if name in SKIP_NAMES:
                continue
            p = os.path.join(root, name)
            if os.path.isfile(p):
                rows.append(f"{sha256(p)}  {os.path.relpath(p, HERE)}")
    with open(os.path.join(HERE, "SHA256SUMS"), "w") as f:
        f.write("\n".join(rows) + "\n")
    print(f"wrote SHA256SUMS entries={len(rows)}")

if __name__ == "__main__":
    main()
