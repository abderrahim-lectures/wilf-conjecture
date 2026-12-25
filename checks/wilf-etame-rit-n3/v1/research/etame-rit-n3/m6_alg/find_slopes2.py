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
M=[(0,0,3),(0,3,0),(1,0,2),(1,2,0),(2,0,1),(2,1,0),(3,0,0)]
X={ (i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k<=3 and not (i>=0 and j>=1 and k>=1) }
print(len(X), sorted(X))
sols=all_inj_slopes(X,16)
print('num slopes',len(sols)); print(sols[:40])
# check phi bijective and images
for a in sols[:5]:
    print(a, sorted(sum(a[t]*u[t] for t in range(3))%16 for u in X))
