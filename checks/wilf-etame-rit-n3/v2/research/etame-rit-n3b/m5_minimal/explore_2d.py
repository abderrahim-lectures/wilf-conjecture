import sys, itertools
from collections import Counter, defaultdict
from pathlib import Path
REPO=Path('../../..').resolve()
sys.path.insert(0,str(REPO/'research/etame-rit-n3'))
import ritlib as R

def parts_downsets(maxsize):
    # yield all partitions with area <= maxsize via recursive nonincreasing
    def rec(rem, maxpart, cur):
        yield tuple(cur)
        # add next part <= min(maxpart, rem)
        for p in range(min(maxpart,rem),0,-1):
            cur.append(p)
            yield from rec(rem-p,p,cur)
            cur.pop()
    for s in range(1,maxsize+1):
        for p in R.partitions(s):
            yield p

# Use ritlib.partitions for each area
def shape2d(part):
    return frozenset((i,j,0) for i,h in enumerate(part) for j in range(h))

def margin2d(X):
    V,L,E=R.graph_data(X)
    vm=R.vm_net_certificate(X)[0]
    m=len(X); D=sum(1 for u in X if sum(u)>=2)
    return vm,m,D,(3*vm-2*D)

M=25
wild=[]; total=0; min_marg=0; cnt=Counter()
for s in range(1,M+1):
    for p in R.partitions(s):
        X=shape2d(p); total+=1
        n1=R.n1_of(X)
        if n1!=2: continue
        vm,mm,D,marg=margin2d(X)
        cnt[s]+=1
        if marg<0:
            wild.append((s,p,vm,D,marg))
print("2D downsets area <=",M,"total",total,"n1=2",sum(cnt.values()),"wild",len(wild))
print('wild by size:',dict(sorted(Counter(w[0] for w in wild).items())))
print('min margin',min(w[4] for w in wild))
# minimal under inclusion among partitions (λ contains μ via cells)
wset=[shape2d(w[1]) for w in wild]
minimal=[]
for i,(s,p,vm,D,marg) in enumerate(wild):
    X=wset[i]
    if not any(len(Y)<len(X) and Y<=X for Y in wset):
        minimal.append(wild[i])
print('minimal wild 2D count:',len(minimal))
for z in minimal[:20]: print(z)
# Check if T3 = partition (4,3,2,1)? Wait T3={(i,j):i+j<=3} row lengths 4,3,2,1 area10.
print("T3 partition (4,3,2,1):",margin2d(shape2d((4,3,2,1))))
# check all wild contain T3?
T3=shape2d((4,3,2,1))
print('all wild contain T3?',all(T3<=X for X in wset), 'size of T3',len(T3))
