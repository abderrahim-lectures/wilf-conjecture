import sys,json,itertools,random
from collections import Counter
from pathlib import Path
REPO=Path('../../..').resolve(); sys.path.insert(0,str(REPO/'research/etame-rit-n3'))
sys.path.insert(0,str(REPO/'research/etame-rit-n3/m3_slice'))
import boxgen; sys.path.pop(0); import ritlib as R
mins=json.load(open('minimal14.json'))
minperms=[{frozenset((u[p[0]],u[p[1]],u[p[2]]) for u in frozenset(map(tuple,z['canon']))) for p in itertools.permutations(range(3))} for z in mins]
def contains_min(X): return any(any(Y<=X for Y in ps) for ps in minperms)
allD3=boxgen.all_divsets_degree(3,3)
avoid=[X for X in allD3 if R.n1_of(X)==3 and not contains_min(X)]
def margin(X):
    m=len(X); D=m-4; V,L,E=R.graph_data(X); vm=R.vm_subset_dp(X); return 4*vm-2*D,vm
def addable(X,Dmax=6):
    # monomials degree >=4 <=Dmax whose all immediate predecessors in X
    out=[]
    for deg in range(4,Dmax+1):
        for u in itertools.product(range(deg+1),repeat=3):
            if sum(u)!=deg: continue
            if u in X: continue
            ok=True
            for i in range(3):
                if u[i]>0:
                    v=list(u); v[i]-=1
                    if tuple(v) not in X: ok=False; break
            if ok: out.append(u)
    return out

# look at m=16 avoid skeletons
s16=[X for X in avoid if len(X)==16]
print('m16 avoid',len(s16))
# sample one skeleton, list addable up to deg6 and margins
X=s16[0]; m0,vm0=margin(X)
print('base m',len(X),'vm',vm0,'margin',m0,'X',sorted(X))
for Dmax in [4,5,6]:
    adds=addable(X,Dmax)
    res=[]
    for w in adds:
        Y=frozenset(set(X)|{w}); mm,vm=margin(Y)
        res.append((mm,m0,vm-vm0,w))
    print('Dmax',Dmax,'addable',len(adds),'margin hist',Counter(z[0] for z in res),'min',min(res) if res else None)
    print(' sample',sorted(res)[:10])

# greedy descent over all m16 skeletons: repeatedly add addable point with minimum new margin (with lookahead none)
wild=[]
for idx,X in enumerate(s16):
    X=frozenset(X); cur,vm=margin(X)
    steps=[]
    for step in range(12):
        adds=addable(X,6)
        if not adds: break
        best=None
        for w in adds:
            Y=frozenset(set(X)|{w}); mm,vmy=margin(Y)
            key=(mm,vmy)
            if best is None or key<best[0]: best=(key,w,mm,vmy)
        if best is None: break
        (mm,vmy),w,bmm,bvm=best
        if bmm>=cur and step>0: # local min, stop? maybe try random
            pass
        X=frozenset(set(X)|{w}); cur=bmm; vm=bvm; steps.append((w,cur))
        if cur<0:
            # check contains minimal
            assert not contains_min(X), 'contains minimal?!'
            wild.append((idx,len(X),cur,sorted(X),steps)); break
print('greedy found wild extensions of m16 avoid:',len(wild))
for z in wild[:5]: print(' WILD m',z[1],'margin',z[2],'steps',z[4][-5:],'X',z[3])
