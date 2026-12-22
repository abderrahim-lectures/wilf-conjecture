#!/usr/bin/env python3
"""Regenerate SHA256SUMS for every regular file in the package except
SHA256SUMS itself and __pycache__/*.pyc caches."""
import hashlib, os

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
out = []
for dirpath, dirnames, filenames in os.walk(ROOT):
    dirnames[:] = sorted(d for d in dirnames if d != '__pycache__')
    for fn in sorted(filenames):
        if fn == 'SHA256SUMS' or fn.endswith('.pyc') or fn.endswith('.tmp'):
            continue
        p = os.path.join(dirpath, fn)
        if not os.path.isfile(p):
            continue
        rel = os.path.relpath(p, ROOT)
        h = hashlib.sha256()
        with open(p, 'rb') as f:
            for b in iter(lambda: f.read(1 << 20), b''):
                h.update(b)
        out.append((rel, h.hexdigest(), os.path.getsize(p)))
out.sort()
with open(os.path.join(ROOT, 'SHA256SUMS'), 'w') as f:
    for rel, h, sz in out:
        f.write(f'{h}  {rel}\n')
print(f'manifest entries={len(out)}')
