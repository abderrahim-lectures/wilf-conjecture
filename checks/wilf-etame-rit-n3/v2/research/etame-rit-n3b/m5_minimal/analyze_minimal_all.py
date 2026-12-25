import sys, json, itertools, hashlib, time
from collections import Counter, defaultdict
from pathlib import Path
REPO = Path('../../..').resolve()
sys.path.insert(0, str(REPO/'research/etame-rit-n3'))
import ritlib as R

S3=list(itertools.permutations(range(3)))
def canon(X): return min(tuple(sorted((u[p[0]],u[p[1]],u[p[2]]) for u in X)) for p in S3)
def is_downset(X):
    X=set(X)
    if (0,0,0) not in X: return False
    for u in X:
        for i in range(3):
            if u[i]>0:
                v=list(u); v[i]-=1
                if tuple(v) not in X: return False
    return True

def parse_m3(path, hasD=True):
    rows=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        m,D,c,nV,vm,ln=map(int,t[:6])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[6:6+ln])
        assert len(X)==m and is_downset(X)
        rows.append(dict(m=m,c=c,nV=nV,vm=vm,margin=4*vm-2*(m-4),X=X,src=path.name,n1=3))
    return rows
def parse_m7(path):
    rows=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        m,vm,marg,n1,D=map(int,t[:5])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[5:])
        assert len(X)==m and is_downset(X)
        V,L,E=R.graph_data(X)
        rows.append(dict(m=m,c=len(R.corners_of(X)),nV=len(V),vm=vm,margin=marg,X=X,src=path.name,n1=n1))
    return rows

raw=[]
data=json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
for r in data:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
    raw.append(dict(m=r['m'],c=r['corners'],nV=r['V'],vm=r['vm'],margin=r['margin'],X=X,src='small20',n1=3))
base=REPO/'research/etame-rit-n3/m3_slice'
raw+=parse_m3(base/'wild_box444.txt',False)
raw+=parse_m3(base/'wild_box533.txt',False)
raw+=parse_m3(base/'wild_box543.txt',False)
raw+=parse_m7(REPO/'research/etame-rit-n3/m7_formal/d4_wild_canon.txt')
# dedupe by canon
seen={}
for r in raw:
    k=canon(r['X'])
    if k not in seen: seen[k]=dict(r,canon=k)
    else:
        # merge src
        if r['src'] not in seen[k]['src']:
            seen[k]['src']=seen[k]['src']+'+'+r['src']
rows=list(seen.values())
print('unique wild orbits (all data, n1=2,3):',len(rows))
print('by n1,m:',dict(sorted(Counter((r['n1'],r['m']) for r in rows).items())))

# minimal under inclusion
by_size=defaultdict(list)
for i,r in enumerate(rows): by_size[r['m']].append(i)
sizes=sorted(by_size)
perms_cache={}
def get_perms(i):
    if i not in perms_cache:
        X=rows[i]['X']
        perms_cache[i]=[frozenset((u[p[0]],u[p[1]],u[p[2]]) for u in X) for p in S3]
    return perms_cache[i]
witness=[None]*len(rows)
for i,r in enumerate(rows):
    X=r['X']
    for s in sizes:
        if s>=r['m']: break
        for j in by_size[s]:
            if any(Yp<=X for Yp in get_perms(j)):
                witness[i]=j; break
        if witness[i] is not None: break
min_idx=[i for i in range(len(rows)) if witness[i] is None]
print('globally minimal wild orbits:',len(min_idx))
print('minimal by (n1,m):',dict(sorted(Counter((rows[i]['n1'],rows[i]['m']) for i in min_idx).items())))
print('minimal by (m,margin,c):',dict(sorted(Counter((rows[i]['m'],rows[i]['margin'],rows[i]['c']) for i in min_idx).items())))

# nonminimal by m/n1: witness types
for m in sizes:
    cnt=Counter()
    for i,r in enumerate(rows):
        if r['m']==m:
            if witness[i] is None: cnt[('MIN',r['n1'])]+=1
            else: cnt[('w',rows[witness[i]]['n1'],rows[witness[i]]['m'])]+=1
    print('m',m,'orbits',sum(cnt.values()),dict(sorted(cnt.items(),key=lambda kv:str(kv[0]))))

# print n1=2 minimal shapes and all n1=2 rows
print('\nn1=2 wild rows:')
for i,r in enumerate(rows):
    if r['n1']==2:
        print(' m',r['m'],'c',r['c'],'vm',r['vm'],'marg',r['margin'],'minimal',witness[i] is None,'X',sorted(r['X']))
