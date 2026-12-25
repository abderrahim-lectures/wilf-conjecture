import json,hashlib
from collections import Counter
from pathlib import Path
import subprocess, sys
# reuse verifier functions without running main
import verify_all as V
rows=V.load_wild_orbits()
for r in rows:
    X=r['X']; import ritlib as R
    Vv,L,E=R.graph_data(X); r['c']=len(R.corners_of(X)); r['V']=len(Vv); r['loops']=len(L); r['edges']=len(E)
    r['n1']=R.n1_of(X); r['D']=sum(1 for u in X if sum(u)>=2)
    r['margin']=(r['n1']+1)*r['vm']-2*r['D']
by_size={}
for i,r in enumerate(rows): by_size.setdefault(r['m'],[]).append(i)
pcache={}
def perms_of(i):
    if i not in pcache:
        X=rows[i]['X']; pcache[i]=[frozenset((u[p[0]],u[p[1]],u[p[2]]) for u in X) for p in V.S3]
    return pcache[i]
minim=[]
for i,r in enumerate(rows):
    ok=True
    for s in sorted(by_size):
        if s>=r['m']: break
        for j in by_size[s]:
            if any(Y<=r['X'] for Y in perms_of(j)): ok=False; break
        if not ok: break
    if ok: minim.append(i)
cert=json.load(open('wild_certificates.json'))
bycanon={tuple(tuple(u) for u in r['canon']):r for r in cert}
out=[]
for i in minim:
    r=rows[i]; X=r['X']
    out.append(dict(m=r['m'],n1=r['n1'],D=r['D'],c=r['c'],V=r['V'],loops=r['loops'],edges=r['edges'],vm=r['vm'],
                    margin=r['margin'],canon=[list(u) for u in r['canon']],
                    corners=[list(u) for u in sorted(V.R.corners_of(X))],
                    degree_profile=dict(sorted(Counter(sum(u) for u in X).items())),
                    cert=bycanon[r['canon']]['cert']))
out.sort(key=lambda z:(z['m'],z['n1'],z['canon']))
blob=json.dumps(out,sort_keys=True,separators=(',',':')).encode()
Path('minimal14.json').write_bytes(blob)
print('minimal14 count',len(out),'bytes',len(blob),'sha256',hashlib.sha256(blob).hexdigest())
print('cert types',Counter(z['cert']['type'] for z in out))
print('m17 certs',Counter((z['cert']['p'],z['cert']['K']) for z in out if z['m']==17))
