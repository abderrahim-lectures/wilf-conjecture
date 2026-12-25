#!/usr/bin/env python3
"""Build exact non-injectivity certificates for every wild downset orbit in all
available exact enumeration data (size<=20, degree<=4, boxes 4x4x4, 5x4x3, 5x3x3).
All integer arithmetic; exact exhaustive finite predicates only.
"""
import sys, json, itertools, math, time, hashlib
from collections import Counter, defaultdict
from pathlib import Path
HERE=Path(__file__).resolve().parent
REPO=HERE/Path('../../..')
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
def parse_m3(path):
    rows=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        m,D,c,nV,vm,ln=map(int,t[:6])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[6:6+ln])
        assert len(X)==m and is_downset(X)
        rows.append(dict(m=m,n1=3,c=c,nV=nV,vm=vm,X=X,src=path.name))
    return rows
def parse_m7(path):
    rows=[]
    for line in open(path):
        t=line.split()
        if not t: continue
        m,vm,marg,n1,D=map(int,t[:5])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[5:])
        assert len(X)==m and is_downset(X)
        rows.append(dict(m=m,n1=n1,c=None,nV=None,vm=vm,X=X,src=path.name))
    return rows

raw=[]
data=json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
for r in data:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
    raw.append(dict(m=r['m'],n1=3,c=r['corners'],nV=r['V'],vm=r['vm'],X=X,src='wild_m20'))
base=REPO/'research/etame-rit-n3/m3_slice'
raw+=parse_m3(base/'wild_box444.txt')
raw+=parse_m3(base/'wild_box533.txt')
raw+=parse_m3(base/'wild_box543.txt')
raw+=parse_m7(REPO/'research/etame-rit-n3/m7_formal/d4_wild_canon.txt')
seen={}
for r in raw:
    k=canon(r['X'])
    if k not in seen: seen[k]=dict(r,canon=k,srcs=[r['src']])
    else:
        assert seen[k]['vm']==r['vm'] and seen[k]['m']==r['m']
        if r['src'] not in seen[k]['srcs']: seen[k]['srcs'].append(r['src'])
rows=sorted(seen.values(), key=lambda r:(r['m'],r['canon']))
print('unique wild orbits:',len(rows),flush=True)

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def divisors(n): return [d for d in range(2,n) if n%d==0]

def moment_minimal_K(X,p,Kmax):
    """Return minimal K in [1,Kmax] such that no nonzero a mod p satisfies
    sum_u (a.u)^j =0 mod p for j=1..K; or None if solutions survive all K."""
    pts=list(X)
    # k=1: linear
    S=[sum(u[i] for u in pts)%p for i in range(3)]
    cur=[]
    if S==[0,0,0]:
        for a in itertools.product(range(p),repeat=3):
            if a!=(0,0,0): cur.append(a)
    else:
        for a in itertools.product(range(p),repeat=3):
            if a==(0,0,0): continue
            if (a[0]*S[0]+a[1]*S[1]+a[2]*S[2])%p==0: cur.append(a)
    if Kmax==1: return 1 if not cur else None
    if not cur: return 1
    for k in range(2,Kmax+1):
        nxt=[]
        for a in cur:
            s=0
            for u in pts:
                v=(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p
                s+=pow(v,k,p)
            if s%p==0: nxt.append(a)
        cur=nxt
        if not cur: return k
    return None

def balanced(X,a,q,m):
    need=m//q; cnt=[0]*q
    for u in X: cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
    return all(c==need for c in cnt)
def balance_nonzero_exists(X,q,m):
    for a in itertools.product(range(q),repeat=3):
        if a==(0,0,0): continue
        if balanced(X,a,q,m): return True
    return False
def b_alpha(Xs,al):
    return sum(1 for u in Xs if (u[0]+al[0],u[1]+al[1],u[2]+al[2]) not in Xs)

CB_R=4
CB_ALPHAS=[al for al in itertools.product(range(-CB_R,CB_R+1),repeat=3) if al!=(0,0,0)]

t0=time.time(); stats=Counter(); cert_rows=[]
for idx,r in enumerate(rows):
    m=r['m']; X=r['X']; Xs=set(X); fac=factor(m)
    cert=None
    # 1. moment obstruction on some prime p|m, K<=3 if possible
    for p in sorted(fac):
        if p<5: continue
        K=moment_minimal_K(X,p,min(3,p-2))
        if K is not None:
            cert=dict(type='moment',p=p,K=K); break
    if cert is None:
        # 2. proper divisor balance obstruction
        for q in divisors(m):
            if not balance_nonzero_exists(X,q,m):
                cert=dict(type='divbal',q=q); break
    if cert is None:
        # 3. full moment p-2 on primes >=5
        for p in sorted(fac):
            if p>=5:
                Kmax=p-2
                K=moment_minimal_K(X,p,Kmax)
                if K is not None:
                    cert=dict(type='moment',p=p,K=K); break
    if cert is None:
        # 4. candidate + cycle-boundary
        qs=divisors(m)
        cands=[a for a in itertools.product(range(m),repeat=3) if a!=(0,0,0)
               and all(balanced(X,(a[0]%q,a[1]%q,a[2]%q),q,m) for q in qs)]
        if not cands:
            cert=dict(type='divbal_all')
        else:
            bs={al:b_alpha(Xs,al) for al in CB_ALPHAS}
            alive=list(cands)
            for al,b in sorted(bs.items(), key=lambda kv:(kv[1],kv[0])):
                if not alive: break
                alive=[a for a in alive if math.gcd((a[0]*al[0]+a[1]*al[1]+a[2]*al[2])%m,m)<=b]
            if not alive:
                cert=dict(type='cand_cb',candidates=len(cands),R=CB_R)
            else:
                cert=dict(type='SURVIVES',alive=len(alive))
                print('WARNING survives',m,r['canon'],len(alive))
    assert cert is not None and cert['type']!='SURVIVES'
    # invariants from coordinates (exact basic counts; vm from source file)
    V,L,E=R.graph_data(X)
    c=len(R.corners_of(X))
    assert len(V)==m-1-c
    n1=R.n1_of(X); D=sum(1 for u in X if sum(u)>=2)
    margin=(n1+1)*r['vm']-2*D
    assert margin<0
    cert_rows.append(dict(canon=[list(u) for u in r['canon']],m=m,n1=n1,D=D,vm=r['vm'],
                          margin=margin,c=c,V=len(V),loops=len(L),edges=len(E),
                          srcs=r['srcs'],cert=cert))
    if idx%400==0: print(' cert progress',idx,'elapsed',round(time.time()-t0,1),flush=True)
print('done elapsed',round(time.time()-t0,1))
bytype=dict(Counter(r['cert']['type'] for r in cert_rows))
print('by cert type:',bytype)
print('moment p,K hist:',dict(sorted(Counter((r['cert']['p'],r['cert']['K']) for r in cert_rows if r['cert']['type']=='moment').items())))
print('divbal q hist:',dict(sorted(Counter(r['cert']['q'] for r in cert_rows if r['cert']['type']=='divbal').items())))
print('cand_cb candidate hist:',dict(sorted(Counter(r['cert']['candidates'] for r in cert_rows if r['cert']['type']=='cand_cb').items())))
blob=json.dumps(cert_rows,sort_keys=True,separators=(',',':')).encode()
sha=hashlib.sha256(blob).hexdigest()
(HERE/'wild_certificates.json').write_bytes(blob)
print('wrote wild_certificates.json bytes',len(blob),'sha256',sha)
