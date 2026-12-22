#!/usr/bin/env python3
"""Full-alpha exact 3D CAD for any n=3 profile with two primitive
generators at levels (l1,l2) (l1<=l2), using cad_n3.py.
Writes work/cadfull_Q{Q}_L{l1}_{l2}_{ordered}.json and asserts minC >= H(Q,3)."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cad_n3
from h_farey import H_cell
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
Q = int(sys.argv[1]); l1 = int(sys.argv[2]); l2 = int(sys.argv[3])
ordered = bool(int(sys.argv[4])) if len(sys.argv) > 4 else False
H, _ = H_cell(Q, 3)
t0 = time.time()
setup, run = cad_n3.make_cad(Q, 1, l1, l2, ordered)
res = run(queries=())
minC = res['minC']
assert minC >= H, (Q, l1, l2, ordered, minC, H)
# reconstruct profile p (length Q-1)
p = [0]*(Q-1)
if l1 == 1:
    p[0] += 2   # m and one level-1 primitive
    u = l2
    p[u-1] += 1
else:
    p[0] += 1   # only m at level 1
    p[l1-1] += 1
    p[l2-1] += 1
assert sum(p) == 3 and len(p) == Q-1
out = dict(Q=Q, l1=l1, l2=l2, ordered=ordered, p=p, H=H, minC=minC,
           cells=res['cells'], samples=res['samples'],
           eta=res['arg'][4] if res['arg'] else None,
           elapsed=round(time.time()-t0, 2), method='cad_n3.make_cad(Q,1,l1,l2,ordered)')
fn = f'cadfull_Q{Q}_L{l1}_{l2}_{int(ordered)}.json'
json.dump(out, open(os.path.join(HERE, 'work', fn), 'w'), indent=1)
print(f'FULL CAD PASS Q={Q} L=({l1},{l2},{ordered}) p={p} minC={minC} >= H={H} '
      f'cells={res["cells"]} samples={res["samples"]} time={round(time.time()-t0,2)}s')
