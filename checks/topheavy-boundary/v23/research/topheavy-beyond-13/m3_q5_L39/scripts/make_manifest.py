#!/usr/bin/env python3
"""Generate SHA256SUMS over this D3 package (excluding SHA256SUMS itself)."""
import hashlib, os
HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
def sha256(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()
entries = []
for root, dirs, files in os.walk(MY):
    dirs[:] = [d for d in dirs if d not in ('.scratch', '__pycache__')]
    for fn in files:
        p = os.path.join(root, fn)
        rel = os.path.relpath(p, MY)
        if rel == 'SHA256SUMS' or rel.endswith('.pyc'):
            continue
        entries.append((rel, sha256(p)))
entries.sort()
with open(os.path.join(MY, 'SHA256SUMS'), 'w') as f:
    for rel, h in entries:
        f.write(f'{h}  {rel}\n')
print(f'manifest entries={len(entries)}')
