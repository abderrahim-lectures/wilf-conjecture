import sys,time
from collections import Counter
from pathlib import Path
REPO=Path('../../..').resolve(); sys.path.insert(0,str(REPO/'research/etame-rit-n3'))
import ritlib as R
def shape2d(p): return frozenset((i,j,0) for i,h in enumerate(p) for j in range(h))
def contains_T3(p): return len(p)>=4 and p[0]>=4 and p[1]>=3 and p[2]>=2 and p[3]>=1
def greedy_lb(X):
    V,L,E=R.graph_data(X)
    base=len(L)
    e2=[];e1=[]
    for u,v in E:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt==2:e2.append((u,v))
        elif wt==1:e1.append((u,v))
    used=set(); tot=base
    for u,v in e2:
        if u not in used and v not in used:
            used.add(u);used.add(v);tot+=2
    for u,v in e1:
        if u not in used and v not in used:
            used.add(u);used.add(v);tot+=1
    return tot
M=int(sys.argv[1]) if len(sys.argv)>1 else 40
t0=time.time(); total=0; fallback=0; bad=[]; hist=Counter()
for s in range(1,M+1):
    for p in R.partitions(s):
        if len(p)<2 or p[0]<2: continue
        if contains_T3(p): continue
        total+=1
        X=shape2d(p); m=s; D=m-3
        lb=greedy_lb(X)
        if 3*lb<2*D:
            fallback+=1
            vm=R.vm_net_certificate(X)[0]
            if 3*vm<2*D: bad.append((m,p,lb,vm,3*vm-2*D))
            hist[3*vm-2*D]+=1
print('M',M,'total T3-free n1=2 shapes',total,'fallback',fallback,'bad',len(bad),'elapsed',round(time.time()-t0,2))
print('fallback margin hist',dict(sorted(hist.items())))
if bad: print(bad[:5])
