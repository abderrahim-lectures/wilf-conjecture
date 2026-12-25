import sys, itertools
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets

def all_inj_slopes(X,m,n=3):
    Xl=list(X); sols=[]
    for a in itertools.product(range(m),repeat=n):
        seen=set(); ok=True
        for e in Xl:
            r=sum(a[i]*e[i] for i in range(n))%m
            if r in seen: ok=False;break
            seen.add(r)
        if ok: sols.append(a)
    return sols

ds=all_divsets(3,3)
# target shape with H (1,3,5,7) and c=7
cands=[]
for X in ds:
    if len(X)!=16: continue
    H=tuple(sum(1 for u in X if sum(u)==d) for d in range(4))
    if H==(1,3,5,7):
        cands.append(X)
print('cands',len(cands))
for X in cands[:3]:
    print('X=',sorted(X))
    sols=all_inj_slopes(X,16)
    print('num slopes',len(sols),'sols sample',sols[:10])
