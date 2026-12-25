#!/usr/bin/env python3
"""Deterministic exact-search chunk layout for cell (q,|L|)=(5,39).

Two-phase deterministic layout of the 39,212 width-feasible rows:
  * chunks 0..534: 25 consecutive rows each (rows 0..13,374), matching the
    initial 25-row chunking used for the first search runs;
  * chunks 535..26,371: one row each (rows 13,375..39,211), so that the
    heavy frontier rows are banked individually.
Writes cells/q5_L39/search_chunks/chunk_XXXX.txt (4-digit index) and
chunks_manifest.txt with exact row ranges and SHA-256 hashes.
"""
import hashlib, os, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L39')
CH = os.path.join(CELL, 'search_chunks')
OLD_CHUNKS = 535
OLD_SIZE = 25
os.makedirs(CH, exist_ok=True)
rows = open(os.path.join(CELL, 'width_feasible_q5_L39.txt')).readlines()
assert all(l.strip() for l in rows)
n = len(rows)
assert n == 39212, n
old_end = OLD_CHUNKS * OLD_SIZE
assert old_end == 13375


def sha(b):
    return hashlib.sha256(b).hexdigest()


man = []
chunks = []
for c in range(OLD_CHUNKS):
    chunks.append(rows[c * OLD_SIZE:(c + 1) * OLD_SIZE])
for r in range(old_end, n):
    chunks.append([rows[r]])
assert len(chunks) == OLD_CHUNKS + (n - old_end) == 26372
pos = 0
for i, chunk in enumerate(chunks):
    p = os.path.join(CH, f'chunk_{i:04d}.txt')
    with open(p, 'w') as f:
        f.writelines(chunk)
    man.append(f'{i} start={pos} end={pos+len(chunk)} rows={len(chunk)} sha256={sha(open(p,"rb").read())}')
    pos += len(chunk)
assert pos == n
with open(os.path.join(CH, 'chunks_manifest.txt'), 'w') as f:
    f.write('\n'.join(man) + '\n')
print(f'search chunks={len(man)} rows={n} old_chunks={OLD_CHUNKS}x{OLD_SIZE} fine_rows={n-old_end}')
