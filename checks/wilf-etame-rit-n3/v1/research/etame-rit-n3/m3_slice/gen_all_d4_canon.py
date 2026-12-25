#!/usr/bin/env python3
"""Enumerate all s=3 3-var downsets of max degree <=4, canonicalize under S3,
and write them in the input format of resinj.c (all_d4_canon.txt)."""
import itertools, time
from boxgen import all_divsets_degree

def canon(X):
    X = tuple(sorted(X)); best = None
    for p in itertools.permutations(range(3)):
        Y = tuple(sorted(tuple(u[p[i]] for i in range(3)) for u in X))
        if best is None or Y < best: best = Y
    return best

seen = set(); s3 = 0; t = time.time()
for X in all_divsets_degree(3, 4):
    s = sum(1 for i in range(3) if tuple(1 if j == i else 0 for j in range(3)) in X)
    if s != 3: continue
    s3 += 1; seen.add(canon(X))
print('labeled s3', s3, 'canonical', len(seen), 'time %.1f' % (time.time()-t))
with open('all_d4_canon.txt', 'w') as f:
    for X in sorted(seen, key=lambda z: (len(z), z)):
        f.write(f"{len(X)} {len(X)} 0 0 0 {len(X)} " +
                ' '.join(f"{a},{b},{c}" for a,b,c in X) + '\n')
