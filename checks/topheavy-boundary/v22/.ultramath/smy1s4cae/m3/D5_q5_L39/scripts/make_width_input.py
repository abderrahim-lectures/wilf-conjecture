#!/usr/bin/env python3
"""Build the width-LP input for q=5,L=39 from the completed sharp stage and
split it into deterministic resumable chunks.

Input rows of width_lp.py: the sharp-feasible rows of all 8 chunks c00..c07
(every other LP-survivor row of each chunk carries an exact sharpened-window
Farkas certificate).  The width model adds the per-level offset-interval
bounds to the sharpened-window model, so every width certificate is valid
for the sharp model too and every sharp certificate is a width certificate.

Usage: python3 make_width_input.py [nchunks=20]
"""
import hashlib, os, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L39')
SC = os.path.join(CELL, 'sharp_chunks')
NCH = int(sys.argv[1]) if len(sys.argv) > 1 else 20
NSC = 8


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


rows = []
for c in range(NSC):
    p = os.path.join(SC, f'q5_L39_c{c:02d}_sharp_feasible.txt')
    rows.extend(open(p).readlines())
assert len(set(rows)) == len(rows), 'duplicate rows in width input'
merged = os.path.join(CELL, 'sharp_feasible_q5_L39.txt')
with open(merged, 'w') as f:
    f.writelines(rows)
print(f'sharp_feasible_all8={len(rows)} sha256={sha(merged)}')

W = os.path.join(CELL, 'width_chunks')
os.makedirs(W, exist_ok=True)
base = len(rows) // NCH
rem = len(rows) % NCH
pos = 0
man = []
for c in range(NCH):
    cnt = base + (1 if c < rem else 0)
    cd = os.path.join(W, f'c{c:02d}')
    os.makedirs(cd, exist_ok=True)
    chunk = rows[pos:pos + cnt]
    p = os.path.join(cd, 'sharp_feasible_q5_L39.txt')
    with open(p, 'w') as f:
        f.writelines(chunk)
    h = sha(p)
    man.append(f'c{c:02d} start={pos} end={pos+cnt} rows={cnt} sha256={h}')
    pos += cnt
    open(os.path.join(cd, 'rows.sha256'), 'w').write(h + '  sharp_feasible_q5_L39.txt\n')
with open(os.path.join(W, 'chunks_manifest.txt'), 'w') as f:
    f.write('\n'.join(man) + '\n')
print(f'width chunks={NCH} first_rows={base + (1 if rem else 0)} last_rows={base}')
