import sys, json, itertools, math, time
from collections import Counter, defaultdict
from pathlib import Path
REPO = Path('../../..').resolve()
sys.path.insert(0, str(REPO/'research/etame-rit-n3'))
import ritlib as R

data = json.loads((REPO/'research/etame-rit-n3/data/wild_m20.json').read_text())
rows=[]
for r in data:
    X=frozenset(R.shape_from_slices([tuple(s) for s in r['seq']]))
    rows.append((r,X))

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

def moment_first_fail(X,a,p,maxK):
    for k in range(1,maxK+1):
        s=0
        for u in X:
            v=(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p
            s=(s+pow(v,k,p))%p
        if s!=0: return k
    return maxK+1

def analyze(X,m,Kmax=6):
    out={}
    for p,e in factor(m).items():
        if p==2: continue
        maxK=min(Kmax,p-2)
        if maxK<=0: continue
        sols_by_K={K:0 for K in range(1,maxK+1)}
        sols_max=0
        failhist=Counter()
        full_solutions=[]
        for a in itertools.product(range(p),repeat=3):
            fk=moment_first_fail(X,a,p,maxK)
            failhist[fk]+=1
            for K in range(1,maxK+1):
                if fk>K: sols_by_K[K]+=1
            if fk>maxK: full_solutions.append(a)
        out[p]=dict(maxK=maxK,sols=sols_by_K,full=full_solutions,failhist=dict(sorted(failhist.items())))
    return out

print('Analyzing all 320 wild shapes with moment equations over prime divisors:')
t0=time.time()
summary=Counter(); worst=0
for idx,(r,X) in enumerate(rows):
    m=r['m']
    an=analyze(X,m,6)
    # find smallest K such that some p has 0 sols for k=1..K (K<=maxK)
    zero=None
    for K in range(1,7):
        for p,d in an.items():
            if K<=d['maxK'] and d['sols'][K]==0:
                zero=(p,K); break
        if zero: break
    if zero is None:
        zero_full=None
        for p,d in an.items():
            if len(d['full'])==0:
                zero_full=(p,d['maxK']); break
        summary[('full-only' if zero_full else 'SURVIVES',zero_full)]+=1
        worst+=1
        if worst<=20:
            print('NO K<=6 obstruction: m',m,'seq',r['seq'],'details', {p:(d['sols'],len(d['full'])) for p,d in an.items()}, 'fullzero',zero_full)
    else:
        summary[zero]+=1
print('summary (p,K) smallest K with zero solutions mod p:', dict(sorted(summary.items(), key=lambda kv:str(kv[0]))))
print('elapsed',time.time()-t0)
