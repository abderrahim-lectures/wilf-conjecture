import sys,random,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx
from rand_search_c45 import downset_from_corners, greedy_vm, exact_vm

def rand_antichain_2layer(c,N,seed):
    pts=set(); tries=0
    while len(pts)<c and tries<20000:
        tries+=1
        p=(random.choice([0,1]), random.randrange(N+1), random.randrange(N+1))
        if p==(0,0,0): continue
        if any(all(p[i]<=q[i] for i in range(3)) or all(q[i]<=p[i] for i in range(3)) for q in pts): continue
        pts.add(p)
    return sorted(pts) if len(pts)==c else None

random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
t0=time.time(); tested=0; low=0; worst=[]
Nmax=int(sys.argv[2]) if len(sys.argv)>2 else 12
iters=int(sys.argv[3]) if len(sys.argv)>3 else 5000
for it in range(iters):
    c=random.choice([4,5])
    cs=rand_antichain_2layer(c,Nmax,it)
    if not cs: continue
    if not all(any(w[i]>=1 for w in cs) for i in range(3)): continue
    X=downset_from_corners(cs); m=len(X)
    if m>300: continue
    tested+=1
    V,L,E=R.graph_data(X); nV=len(V)
    assert len(R.corners_of(X))==c
    g=greedy_vm(X)
    # if greedy below needed, exact
    need=(nV+c-3+1)//2
    if g<need:
        low+=1
        vm=exact_vm(X)
        slack=4*vm-2*(m-4)
        worst.append((slack,m,c,cs,len(L),g,vm,nV))
worst.sort()
print('time',time.time()-t0,'tested',tested,'low',low)
for w in worst[:15]: print(w)
