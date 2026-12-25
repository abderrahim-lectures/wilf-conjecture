import sys, json, itertools, hashlib, time
from collections import Counter, defaultdict
from pathlib import Path
REPO = Path('../../..').resolve()
sys.path.insert(0, str(REPO/'research/etame-rit-n3'))
import ritlib as R

S3 = list(itertools.permutations(range(3)))
def perms(X):
    return [frozenset((u[p[0]],u[p[1]],u[p[2]]) for u in X) for p in S3]
def canon(X):
    return min(tuple(sorted((u[p[0]],u[p[1]],u[p[2]]) for u in X)) for p in S3)
def is_downset(X):
    X=set(X)
    if (0,0,0) not in X: return False
    for u in X:
        for i in range(3):
            if u[i]>0:
                v=list(u); v[i]-=1
                if tuple(v) not in X: return False
    return True

def parse_wild(path, has_D=True):
    rows=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        if has_D:
            m,D,c,nV,vm,ln=map(int,t[:6]); off=6
        else:
            m,_,c,nV,vm,ln=map(int,t[:6]); off=6
        coords=tuple(tuple(map(int,s.split(','))) for s in t[off:off+ln])
        X=frozenset(coords)
        assert len(X)==m and is_downset(X), (path,m,len(X))
        rows.append(dict(m=m,c=c,nV=nV,vm=vm,margin=4*vm-2*(m-4),X=X,src=path.name))
    return rows

families={}
data=json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
rows20=[]
for r in data:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
    rows20.append(dict(m=r['m'],c=r['corners'],nV=r['V'],vm=r['vm'],margin=r['margin'],X=X,src='wild_m20'))
families['small20']=rows20
base=REPO/'research/etame-rit-n3/m3_slice'
families['box444']=parse_wild(base/'wild_box444.txt',has_D=False)
families['box533']=parse_wild(base/'wild_box533.txt',has_D=False)
families['box543']=parse_wild(base/'wild_box543.txt',has_D=False)
families['d4']=parse_wild(base/'wild_d4_canon.txt',has_D=True)
# m5_cyclic 3x3x2 canonical wild
scan=json.loads((REPO/'research/etame-rit-n3/m5_cyclic/scan_3_3_2.json').read_text())
rows332=[]
for w in scan['wild']:
    X=frozenset(map(tuple,w['X']))
    rows332.append(dict(m=w['m'],c=len(w['max']),nV=len(R.graph_data(X)[0]),vm=w['vm'],margin=w['marg'],X=X,src='box332'))
families['box332']=rows332

for name,rows in families.items():
    print(name, len(rows), 'sizes', dict(sorted(Counter(r['m'] for r in rows).items())))

# Global candidates: canonical dedup across all families (same shape up to S3)
cand=[]; seen=set()
for name,rows in families.items():
    for r in rows:
        k=canon(r['X'])
        if k in seen: continue
        seen.add(k); r=dict(r); r['canon']=k; r['srcs']=[name]; cand.append(r)
print('unique wild S3 orbits across all data:', len(cand))

# For each canonical candidate, find whether it contains a proper wild candidate (up to permutation)
# Only compare sizes; store perms of smaller.
by_size=defaultdict(list)
for idx,r in enumerate(cand): by_size[r['m']].append(idx)
minimal=[True]*len(cand)
witness=[None]*len(cand)
sizes=sorted(by_size)
for idx,r in enumerate(cand):
    X=r['X']
    for s in sizes:
        if s>=r['m']: break
        for j in by_size[s]:
            Z=cand[j]['X']
            # quick bounding box / cardinality
            for p in S3:
                Yp=frozenset((u[p[0]],u[p[1]],u[p[2]]) for u in Z)
                if Yp <= X:
                    minimal[idx]=False; witness[idx]=j; break
            if witness[idx] is not None: break
        if witness[idx] is not None: break

min_idx=[i for i,x in enumerate(minimal) if x]
print('globally minimal wild orbits:', len(min_idx))
print('by size:', dict(sorted(Counter(cand[i]['m'] for i in min_idx).items())))
print('by margin:', dict(sorted(Counter(cand[i]['margin'] for i in min_idx).items())))
print('by corners:', dict(sorted(Counter(cand[i]['c'] for i in min_idx).items())))
print('by src:', dict(sorted(Counter(cand[i]['srcs'][0] for i in min_idx).items())))
for i in sorted(min_idx, key=lambda i:(cand[i]['m'],cand[i]['canon'])):
    r=cand[i]
    print('MIN', r['m'], 'c',r['c'],'V',r['nV'],'vm',r['vm'],'margin',r['margin'],'src',r['srcs'], 'X', sorted(r['canon']))

# non-minimal larger ones: smallest witness size distribution
print('\nwitness minimal subset sizes for nonminimal candidates by size:')
for m in sizes:
    cnt=Counter(cand[witness[i]]['m'] for i in range(len(cand)) if cand[i]['m']==m and witness[i] is not None)
    tot=sum(1 for i in range(len(cand)) if cand[i]['m']==m)
    print(' m',m,'total',tot,'minimal',sum(1 for i in range(len(cand)) if cand[i]['m']==m and witness[i] is None),'witness sizes',dict(sorted(cnt.items())))
