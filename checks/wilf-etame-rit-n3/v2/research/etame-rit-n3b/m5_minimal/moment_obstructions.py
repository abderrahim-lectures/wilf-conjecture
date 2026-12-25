import sys, json, itertools, math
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
# global minimal (recompute quickly from earlier list: use size<=20 minimal)
minimal=[]
for i,(r,X) in enumerate(rows):
    if not any(len(Y)<len(X) and Y<=X for r2,Y in rows):
        minimal.append((r,X))
print('minimal m<=20:', len(minimal))

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0:
            f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

def power_sum_mod(X,a,p,k):
    s=0
    for u in X:
        v=(a[0]*u[0]+a[1]*u[1]+a[2]*u[2])%p
        s=(s+pow(v,k,p))%p
    return s

def moment_solutions(X,m,Ks):
    """For each odd prime p|m, count solutions a in F_p^3 to moment equations k=1..K (K<=p-2), and with k=1 only."""
    res={}
    for p,e in factor(m).items():
        if p==2: continue
        maxK=min(max(Ks),p-2)
        sols_all=[]; sols_by_K={}
        # enumerate a mod p; note if p^e divides m, a mod p; equation still necessary
        for a in itertools.product(range(p),repeat=3):
            ok=True; first_fail=None
            pref=[]
            for k in range(1,maxK+1):
                if power_sum_mod(X,a,p,k)!=0:
                    ok=False; first_fail=k; break
                pref.append(k)
            if ok:
                sols_all.append(a)
            for K in Ks:
                if K<=maxK and first_fail is None and len(pref)>=K:
                    pass
        # compute first failure k (or maxK+1 if none)
        failhist=Counter()
        first_solutions={K:0 for K in Ks if K<=maxK}
        for a in itertools.product(range(p),repeat=3):
            fk=maxK+1
            for k in range(1,maxK+1):
                if power_sum_mod(X,a,p,k)!=0:
                    fk=k; break
            failhist[fk]+=1
            for K in first_solutions:
                if fk>K: first_solutions[K]+=1
        res[p]=dict(total=p**3, first_solutions=first_solutions, failhist=dict(sorted(failhist.items())), full_sols=len(sols_all))
    return res

print('\nMoment obstruction on the 66 minimal wild shapes (m<=20):')
obs_counts=Counter()
minimal_moment_data=[]
for r,X in minimal:
    m=r['m']
    Ks=list(range(1,6))
    ms=moment_solutions(X,m,Ks)
    # determine smallest K with zero solutions for any odd p
    zero_at=None; pzero=None
    for p,d in ms.items():
        for K in Ks:
            if K<=p-2 and d['first_solutions'][K]==0:
                zero_at=K; pzero=p; break
        if zero_at is not None: break
    obs_counts[(m,zero_at,pzero)]+=1
    minimal_moment_data.append((r,X,ms,zero_at,pzero))
print('counts by (m, zero_at K, p):', dict(obs_counts))
for r,X,ms,zero_at,pzero in minimal_moment_data:
    if zero_at is None:
        print('NO low-K moment obstruction m',r['m'],'seq',r['seq'])
        print('  details',ms)
print('\nExample details for first few minimal:')
for r,X,ms,zero_at,pzero in minimal_moment_data[:6]:
    print('m',r['m'],'seq',r['seq'],'zero_at',zero_at,pzero)
    for p,d in ms.items():
        print('  p',p,'first_solutions',d['first_solutions'],'failhist',d['failhist'])
