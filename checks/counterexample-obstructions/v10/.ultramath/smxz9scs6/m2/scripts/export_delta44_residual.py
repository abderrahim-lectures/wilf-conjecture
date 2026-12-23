#!/usr/bin/env python3
"""Export deterministic sorted residual call lists for Delta=44:
  work/delta44_afterAK.pkl : all 223,530 R calls after B/K/A
  work/delta44_afterC.pkl  : all 220,814 R calls remaining after global closure
Each element is an exact integer pair (idx, rho).  Also prints SHA-256 of the
pickle bytes for provenance."""
import os, sys, json, pickle, hashlib

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
cert = [json.loads(l) for l in open(os.path.join(HERE, 'certs/delta44_presat.jsonl')) if l.strip()]
clo = {json.loads(l)['idx']: json.loads(l)
       for l in open(os.path.join(HERE, 'certs/delta44_global_closure.jsonl')) if l.strip()}
U = {i for i, r in clo.items() if r['status'] == 'U'}
after_ak = []
for r in cert:
    idx = r['idx']
    for j, ch in enumerate(r['status']):
        if ch == 'R':
            after_ak.append((idx, r['rho_lo'] + j))
after_ak.sort()
after_c = [(i, rho) for i, rho in after_ak if i not in U]
assert len(after_ak) == 223530 and len(after_c) == 220814
outdir = os.path.join(HERE, 'work')
os.makedirs(outdir, exist_ok=True)
for name, arr in [('delta44_afterAK.pkl', after_ak), ('delta44_afterC.pkl', after_c)]:
    data = pickle.dumps(arr, protocol=4)
    with open(os.path.join(outdir, name), 'wb') as f:
        f.write(data)
    print(name, len(arr), hashlib.sha256(data).hexdigest())
