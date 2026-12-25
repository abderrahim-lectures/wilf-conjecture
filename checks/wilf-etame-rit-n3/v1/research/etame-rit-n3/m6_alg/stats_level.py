import sys, itertools, collections
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
sys.path.insert(0,'../../../research/etame-matching')
from lib import all_divsets
from verify_divset_residue import has_injection

def corners(X,n=3):
    return [u for u in X if all(tuple(u[j]+(1 if j==i else 0) for j in range(n)) not in X for i in range(n))]

# injective D<=3 e=3
ds=all_divsets(3,3); cnt=collections.Counter(); examples=[]
for X in ds:
    if len(X)<5: continue
    e=sum(1 for u in X if sum(u)==1)
    if e!=3: continue
    if not has_injection(X,3,len(X)): continue
    cs=corners(X); degs=collections.Counter(sum(u) for u in cs)
    lev=len(degs)==1
    cnt['level' if lev else 'nonlevel']+=1
    pass
    if not lev and len(examples)<10: examples.append((len(X),sorted(cs)))
print('injective D3 e3 level counts',cnt)
for e in examples: print('nonlevel ex',e)

# n=2 injective D<=5 counts level
ds2=all_divsets(2,5); cnt2=collections.Counter(); ex2=[]
for X in ds2:
    e=sum(1 for u in X if sum(u)==1)
    if e!=2: continue
    if not has_injection(X,2,len(X)): continue
    cs=corners(X,2); degs=collections.Counter(sum(u) for u in cs)
    lev=len(degs)==1
    cnt2['level' if lev else 'nonlevel']+=1
    if not lev and len(ex2)<10: ex2.append((len(X),sorted(cs)))
print('n2 injective D5 e2',cnt2)
for e in ex2: print('n2 nonlevel',e)
