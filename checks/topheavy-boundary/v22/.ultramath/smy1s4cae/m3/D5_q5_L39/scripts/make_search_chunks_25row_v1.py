#!/usr/bin/env python3
"""Deterministically split width_feasible_q5_L39.txt into resumable exact
search chunks (uniform CHUNK_ROWS=25 rows; last chunk may be shorter) and
write cells/q5_L39/search_chunks/chunks_manifest.txt."""
import hashlib, os, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L39')
CH = os.path.join(CELL, 'search_chunks')
SIZE = int(sys.argv[1]) if len(sys.argv) > 1 else 25
os.makedirs(CH, exist_ok=True)
rows = open(os.path.join(CELL, 'width_feasible_q5_L39.txt')).readlines()
assert all(l.strip() for l in rows)


def sha(b):
    return hashlib.sha256(b).hexdigest()


man = []
for i in range(0, len(rows), SIZE):
    c = i // SIZE
    chunk = rows[i:i + SIZE]
    p = os.path.join(CH, f'chunk_{c:03d}.txt')
    with open(p, 'w') as f:
        f.writelines(chunk)
    man.append(f'{c} start={i} end={i+len(chunk)} rows={len(chunk)} sha256={sha(open(p,"rb").read())}')
with open(os.path.join(CH, 'chunks_manifest.txt'), 'w') as f:
    f.write('\n'.join(man) + '\n')
print(f'search chunks={len(man)} rows={len(rows)} chunk_size={SIZE}')
