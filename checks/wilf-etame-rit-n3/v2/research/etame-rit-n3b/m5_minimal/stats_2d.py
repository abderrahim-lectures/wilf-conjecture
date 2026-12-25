import sys
from collections import Counter, defaultdict
from pathlib import Path
REPO=Path('../../..').resolve()
sys.path.insert(0,str(REPO/'research/etame-rit-n3'))
import ritlib as R

def shape2d(part): return frozenset((i,j,0) for i,h in enumerate(part) for j in range(h))
def inv(part):
    X=shape2d(part); V,L,E=R.graph_data(X); vm=R.vm_net_certificate(X)[0]
    m=len(X); D=m-3; c=len(R.corners_of(X))
    return m,D,c,vm,3*vm-2*D,len(V),len(L)
M=25
byc=defaultdict(list); bad=[]
for s in range(1,M+1):
    for p in R.partitions(s):
        X=shape2d(p)
        if R.n1_of(X)!=2: continue
        m,D,c,vm,marg,nV,nL=inv(p)
        byc[c].append((m,vm,marg,p))
        if c<=3 and marg<0: bad.append((m,c,vm,marg,p))
        if marg<0 and not all(x>=y for x,y in zip(p[:4],(4,3,2,1))):
            print('T3-free wild?',m,marg,p)
print('c distribution:', {c:len(v) for c,v in sorted(byc.items())})
print('c<=3 wild:',len(bad))
for c in sorted(byc):
    if c<=5:
        minmarg=min(z[2] for z in byc[c]); maxmarg=max(z[2] for z in byc[c])
        print(' c',c,'count',len(byc[c]),'minmargin',minmarg,'maxmargin',maxmarg)
# show c=2,c=3 small examples with worst ratio vm vs (2m-6)/3
for c in [2,3]:
    arr=sorted(byc[c], key=lambda z:(3*z[1]-2*(z[0]-3)))[:10]
    print('worst c',c)
    for m,vm,marg,p in arr[:10]: print('  m',m,'vm',vm,'marg',marg,'p',p)
