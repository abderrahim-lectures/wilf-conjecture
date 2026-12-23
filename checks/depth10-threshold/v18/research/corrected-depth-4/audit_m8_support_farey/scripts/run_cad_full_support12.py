#!/usr/bin/env python3
"""Full-alpha (amax_den=1) exact CAD for q=7,8 n=3 support-{1,2}
profiles using the audited m2 cad_support code (kept verbatim).
Run: python3 scripts/run_cad_full_support12.py Q prof  (prof 0,1,2)."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cad_support as CAD
from h_farey import H_cell
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
Q = int(sys.argv[1]); prof = int(sys.argv[2])
H, hint = H_cell(Q, 3)
t0 = time.time()
setup, run = CAD.make_cad(Q, 1)
res = run(prof, queries=())
minC = res['minC']
assert minC >= H, (Q, prof, minC, H)
name = f'L{prof}'
out = dict(Q=Q, prof=prof, p={'0':[3]+[0]*(Q-2), '1':[2,1]+[0]*(Q-3), '2':[1,2]+[0]*(Q-3)}[str(prof)],
           H=H, minC=minC, cells=res['cells'], samples=res['samples'],
           eta=res['arg'][4] if res['arg'] else None,
           elapsed=round(time.time()-t0, 2), method='cad_support.make_cad(Q,1)')
json.dump(out, open(os.path.join(HERE, 'work', f'cadfull_q{Q}_p{prof}.json'), 'w'), indent=1)
print(f'FULL CAD PASS Q={Q} prof={prof} p={out["p"]} minC={minC} >= H={H} '
      f'cells={res["cells"]} samples={res["samples"]} time={round(time.time()-t0,2)}s')
