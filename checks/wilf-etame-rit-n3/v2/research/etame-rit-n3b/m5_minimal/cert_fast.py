import sys, json, itertools, math, time
from collections import Counter, defaultdict
from pathlib import Path
REPO = Path('../../..').resolve()
sys.path.insert(0, str(REPO/'research/etame-rit-n3'))
import ritlib as R

S3=list(itertools.permutations(range(3)))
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
        m,D,c,nV,vm,ln=map(int,t[:6])
        X=frozenset(tuple(map(int,s.split(','))) for s in t[6:6+ln])
        assert len(X)==m and is_downset(X)
        rows.append((m,c,vm,4*vm-2*(m-4),X))
    return rows

raw=[]
data=json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
for r in data:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
    raw.append((r['m'],r['corners'],r['vm'],r['margin'],X))
base=REPO/'research/etame-rit-n3/m3_slice'
raw+=parse_wild(base/'wild_box444.txt',False)
raw+=parse_wild(base/'wild_box533.txt',False)
raw+=parse_wild(base/'wild_box543.txt',False)
raw+=parse_wild(base/'wild_d4_canon.txt',True)
seen={}
for m,c,vm,marg,X in raw:
    k=canon(X)
    if k not in seen: seen[k]=(m,c,vm,marg,X)
rows=sorted(seen.values(), key=lambda z:(z[0],z[4]))
print('unique wild orbits across all data:',len(rows))

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

def divisors(n): return [d for d in range(2,n) if n%d==0]

def sums_of_powers(X,p,K):
    """return coefficients? just function"""
    pass

def moment_solutions(X,p,K,maxkeep=500):
    """nonzero solutions a mod p to sum_u (a.u)^k =0 mod p for k=1..K."""
    pts=list(X)
    # k=1 linear
    S=[sum(u[i] for u in pts)%p for i in range(3)]
    sols1=[]
    if all(s==0 for s in S):
        for a in itertools.product(range(p),repeat=3):
            if a!=(0,0,0): sols1.append(a)
    else:
        for a in itertools.product(range(p),repeat=3):
            if a==(0,0,0): continue
            if (a[0]*S[0]+a[1]*S[1]+a[2]*S[2])%p==0: sols1.append(a)
    if K==1: return sols1
    # k=2,3 ...
    cur=sols1
    for k in range(2,K+1):
        nxt=[]
        for a in cur:
            s=0
            for u in pts:
                v=(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p
                s+=pow(v,k,p)
            if s%p==0:
                nxt.append(a)
                if len(nxt)>maxkeep: break
        cur=nxt
        if not cur: break
    return cur

def balanced(X,a,q,m):
    need=m//q; cnt=[0]*q
    for u in X: cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
    return all(c==need for c in cnt)

def balance_nonzero(X,q,m,maxkeep=500):
    sols=[]
    for a in itertools.product(range(q),repeat=3):
        if a==(0,0,0): continue
        if balanced(X,a,q,m):
            sols.append(a)
            if len(sols)>maxkeep: return sols
    return sols

t0=time.time()
summary=Counter(); leftovers=[]
for idx,(m,c,vm,marg,X) in enumerate(rows):
    fac=factor(m)
    cert=None; detail=None
    # moment for p>=5 with K=min(3,p-2); for p=3 try K=1 first
    for p in sorted(fac):
        if p>=5:
            K=min(3,p-2)
            ms=moment_solutions(X,p,K,maxkeep=1)
            if not ms:
                cert=('moment',p,K); break
    if cert is None:
        for q in divisors(m):
            if not balance_nonzero(X,q,m,maxkeep=1):
                cert=('divbal',q); break
    if cert is None:
        # try more moments for primes
        for p in sorted(fac):
            if p>=5:
                K=p-2
                ms=moment_solutions(X,p,K,maxkeep=50)
                if not ms:
                    cert=('moment_full',p,K); break
        if cert is None:
            leftovers.append((idx,m,c,vm,marg,X))
    summary[(m,cert[0] if cert else 'left')]+=1
    if idx%300==0: print(' prog',idx,'elapsed',round(time.time()-t0,1),flush=True)
print('phase1 elapsed',round(time.time()-t0,1))
print('after moment/full + divbal: leftovers',len(leftovers))
print('summary',dict(sorted(summary.items(),key=lambda kv:(kv[0][0],str(kv[0][1])))))
# save leftovers to json for next phase
out=[]
for idx,m,c,vm,marg,X in leftovers:
    out.append(dict(idx=idx,m=m,c=c,vm=vm,marg=marg,X=sorted(X)))
Path('leftovers_phase1.json').write_text(json.dumps(out))
