import sys
from collections import Counter, defaultdict
from pathlib import Path
REPO=Path('../../..').resolve()
sys.path.insert(0,str(REPO/'research/etame-rit-n3'))
import ritlib as R
def shape2d(part): return frozenset((i,j,0) for i,h in enumerate(part) for j in range(h))
def contains_T3(p):
    return len(p)>=4 and p[0]>=4 and p[1]>=3 and p[2]>=2 and p[3]>=1
M=25
free=[]
for s in range(1,M+1):
    for p in R.partitions(s):
        if R.n1_of(shape2d(p))!=2: continue
        if contains_T3(p): continue
        X=shape2d(p); vm=R.vm_net_certificate(X)[0]; m=s; D=m-3; c=len(R.corners_of(X))
        free.append((3*vm-2*D,m,c,vm,p))
print('T3-free n1=2 count',len(free),'min margin',min(z[0] for z in free))
print('margin histogram',dict(sorted(Counter(z[0] for z in free).items())))
print('worst examples:')
for z in sorted(free)[:30]: print(z)
# check cases
cases=Counter()
for marg,m,c,vm,p in free:
    cond=[]
    if p[0]<=3: cond.append('w<=3')
    if len(p)<2 or p[1]<=2: cond.append('row2<=2')
    if len(p)<3 or p[2]<=1: cond.append('row3<=1')
    if len(p)<4: cond.append('rows<=3')
    cases[tuple(cond)]+=1
print('case distribution',dict(sorted(cases.items(),key=lambda kv:str(kv[0]))))
