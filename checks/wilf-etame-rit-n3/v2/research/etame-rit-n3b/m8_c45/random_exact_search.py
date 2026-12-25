import sys,random,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from anneal_c45 import build_X, feasible
from anneal_exact import exact_vm_fast
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
iters=int(sys.argv[2]) if len(sys.argv)>2 else 300
N=int(sys.argv[3]) if len(sys.argv)>3 else 7
t0=time.time(); best={4:(10**9,None),5:(10**9,None)}; tested={4:0,5:0}
for it in range(iters):
    if time.time()-t0>80: break
    c=random.choice([4,5])
    cs=None
    for _ in range(1000):
        pts=set()
        for _ in range(200):
            if len(pts)>=c: break
            p=(random.randrange(N+1),random.randrange(N+1),random.randrange(N+1))
            if p==(0,0,0): continue
            if any(all(p[k]<=q[k] for k in range(3)) or all(q[k]<=p[k] for k in range(3)) for q in pts): continue
            pts.add(p)
        if len(pts)==c and feasible(list(pts)): cs=sorted(pts); break
    if not cs: continue
    X=build_X(cs); m=len(X); V,L,E=R.graph_data(X)
    if len(V)>70: continue
    vm=exact_vm_fast(X); margin=4*vm-2*(m-4)
    tested[c]+=1
    if margin<best[c][0]: best[c]=(margin,(cs,m,len(V),len(L),vm))
    if margin<0:
        print('FOUND NEG',c,cs,m,len(V),vm,margin); break
print('time',time.time()-t0,'tested',tested,'best',best)
