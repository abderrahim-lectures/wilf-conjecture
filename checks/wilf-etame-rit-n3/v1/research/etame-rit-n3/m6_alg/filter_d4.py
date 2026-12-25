import sys,time,collections
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets
t=time.time(); ds=all_divsets(3,4); print('enumerated',len(ds),time.time()-t)
cand=[]; stats=collections.Counter()
for X in ds:
    m=len(X); n1=sum(1 for u in X if sum(u)==1); D=m-1-n1
    if D==0: continue
    maxs=[]
    for u in X:
        if all(tuple(u[i]+(1 if j==i else 0) for j in range(3)) not in X for i in range(3)):
            maxs.append(u)
    c=len(maxs)
    ub=(n1+1)*(m-1-c)-2*D
    if ub<0:
        cand.append((m,n1,D,c,ub,X))
print('candidates ub<0:',len(cand),'time',time.time()-t)
# summary by (m,n1,c)
print(collections.Counter((m,n1,c) for m,n1,D,c,ub,X in cand).most_common(20))
# max m etc
print('m range', min(m for m,*_ in cand), max(m for m,*_ in cand))
