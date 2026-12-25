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
        m,D,c,nV,vm,ln=map(int,t[:6]); off=6
        coords=tuple(tuple(map(int,s.split(','))) for s in t[off:off+ln])
        X=frozenset(coords)
        assert len(X)==m and is_downset(X)
        rows.append((m,c,vm,4*vm-2*(m-4),X))
    return rows

base=REPO/'research/etame-rit-n3/m3_slice'
raw=[]
raw+=parse_wild(base/'wild_box444.txt',False)
raw+=parse_wild(base/'wild_box533.txt',False)
raw+=parse_wild(base/'wild_box543.txt',False)
raw+=parse_wild(base/'wild_d4_canon.txt',True)
# 6 extra n1=2 from m7? skip for now if present elsewhere
# dedupe canonical
seen={}
for m,c,vm,marg,X in raw:
    k=canon(X)
    if k not in seen:
        seen[k]=(m,c,vm,marg,X)
print('raw',len(raw),'unique orbits',len(seen))
rows=sorted(seen.values(), key=lambda z:(z[0],z[4]))
print('sizes',dict(sorted(Counter(r[0] for r in rows).items())))

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

def sum_power(X,a,p,k):
    s=0
    for u in X:
        v=(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p
        s+=pow(v,k,p)
    return s%p

def moment_has_nonzero(X,p,K):
    """Return list of nonzero a mod p satisfying power sums k=1..K (K<=p-2), or all if small."""
    sols=[]
    for a in itertools.product(range(p),repeat=3):
        if a==(0,0,0): continue
        ok=True
        for k in range(1,K+1):
            if sum_power(X,a,p,k)!=0:
                ok=False; break
        if ok:
            sols.append(a)
            if len(sols)>200: return sols  # plenty
    return sols

def divisors(n): return [d for d in range(2,n) if n%d==0]

def balanced(X,a,q,m):
    need=m//q; cnt=[0]*q
    for u in X: cnt[(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%q]+=1
    return all(c==need for c in cnt)

def balance_has_nonzero(X,q,m):
    for a in itertools.product(range(q),repeat=3):
        if a==(0,0,0): continue
        if balanced(X,a,q,m): return a
    return None

t0=time.time()
summary=Counter(); leftovers=[]
for idx,(m,c,vm,marg,X) in enumerate(rows):
    fac=factor(m)
    cert=None
    # try moment first for primes p>=5, K=min(3,p-2)
    for p in sorted(fac):
        if p>=5:
            K=min(3,p-2)
            if not moment_has_nonzero(X,p,K):
                cert=('moment3',p); break
    if cert is None:
        # proper divisor balance
        for q in divisors(m):
            if balance_has_nonzero(X,q,m) is None:
                cert=('divbal',q); break
    if cert is None:
        # candidate + cycle boundary
        qs=divisors(m)
        cands=[]
        for a in itertools.product(range(m),repeat=3):
            if a==(0,0,0): continue
            if all(balanced(X,(a[0]%q,a[1]%q,a[2]%q),q,m) for q in qs):
                cands.append(a)
        if not cands:
            cert=('cand_empty',None)
        else:
            # cb filter over alphas
            def b_alpha(al):
                Xs=set(X); return sum(1 for u in X if (u[0]+al[0],u[1]+al[1],u[2]+al[2]) not in Xs)
            alive=list(cands); cuts=[]
            alphas=sorted([al for al in itertools.product(range(-2,3),repeat=3) if al!=(0,0,0)], key=lambda al: b_alpha(al))
            for al in alphas:
                if not alive: break
                b=b_alpha(al)
                new=[a for a in alive if math.gcd((a[0]*al[0]+a[1]*al[1]+a[2]*al[2])%m,m)<=b]
                if len(new)<len(alive):
                    cuts.append((al,b,len(alive),len(new))); alive=new
            if not alive:
                cert=('cand_cb',len(cands))
            else:
                cert=('SURVIVES',len(alive))
                leftovers.append((m,c,vm,marg,X,len(cands),len(alive)))
    summary[(m,cert[0])]+=1
    if idx%300==0: print(' progress',idx,'elapsed',round(time.time()-t0,1),flush=True)

print('elapsed',time.time()-t0)
print('Summary by (m, cert):')
for k,v in sorted(summary.items(), key=lambda kv:(kv[0][0],str(kv[0][1]))):
    print(k,v)
print('leftovers:',len(leftovers))
for z in leftovers[:20]:
    print(' m',z[0],'c',z[1],'vm',z[2],'marg',z[3],'cands',z[5],'alive',z[6],'X',sorted(z[4]))
