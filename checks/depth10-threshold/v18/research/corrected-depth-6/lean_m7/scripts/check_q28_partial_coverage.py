#!/usr/bin/env python3
"""Exact set/coverage check for the partial depth-28 package (no floats)."""
import json, hashlib, sys
from collections import defaultdict
D='../../../research/corrected-depth-6/depth28/'
kept=[]; keptm={}
for l in open(D+'q28_residual_after_margin.jsonl'):
    r=json.loads(l); p=tuple(r['p']); kept.append(p); keptm[p]=(r['margin_J'],r['margin_profile'])
keptS=set(kept)
cert=[]; modes=defaultdict(list); free=0; cell=0
for l in open(D+'certs/q28_residual.jsonl'):
    r=json.loads(l); p=tuple(r['p']); cert.append(p)
    if r['mode']=='free': free+=1; modes[p].append('free')
    else:
        cell+=1; modes[p].append((r['lam'],r['mu'],r['op']))
certS=set(cert)
opens=[tuple(p) for p in json.load(open(D+'q28_open_residual.json'))]
openS=set(opens)
assert len(kept)==2651 and len(keptS)==2651
assert len(opens)==631 and len(openS)==631
assert certS.isdisjoint(openS) and certS|openS==keptS, (len(certS),len(openS),len(keptS))
assert all(m==['free'] for p,m in modes.items() if len(m)==1 and m[0]=='free')
# cell profiles: all 460 fine Farey cells each (exact rational ordering)
from functools import cmp_to_key
from math import gcd
fracs=sorted(set((a//gcd(a,b), b//gcd(a,b)) for b in range(1,28) for a in range(b+1)),
             key=cmp_to_key(lambda x,y: (x[0]*y[1]>y[0]*x[1])-(x[0]*y[1]<y[0]*x[1])))
cells=[]
for i in range(len(fracs)-1):
    a,b=fracs[i],fracs[i+1]
    for lam,mu,op in [(a,a,0),(a,b,1)]:
        lc=str(lam[0]) if lam[1]==1 else f"{lam[0]}/{lam[1]}"
        mc=str(mu[0]) if mu[1]==1 else f"{mu[0]}/{mu[1]}"
        cells.append(f"{lc}|{mc}|{op}")
cells=set(cells); assert len(cells)==460
cellprofs=[p for p,m in modes.items() if any(x!='free' for x in m)]
assert len(cellprofs)==3
for p in cellprofs:
    arr=modes[p]; assert len(arr)==460 and len(set(arr))==460
    got=set(f"{r[0]}|{r[1]}|{int(r[2])}" for r in arr)
    assert got==cells, (p,len(got))
print('kept=2651 certified=2020 (free=%d recs, cell=%d recs, cell_profiles=%d) open=631 union=exact disjoint=yes cell_keys=460'%(free,cell,len(cellprofs)))
print('open_sha256',hashlib.sha256(open(D+'q28_open_residual.json','rb').read()).hexdigest())
