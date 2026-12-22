from q8_conc_lp import build_model, solve, cell_list, Q
import random,time
random.seed(0)
# generate all profiles n=3..8 over 7 parts with p1>=1
def profiles(n):
    def rec(pos,rem,cur):
        if pos==7:
            if rem==0: yield tuple(cur)
            return
        for v in range(0,rem+1):
            if pos==0 and v<1: continue
            yield from rec(pos+1,rem-v,cur+[v])
    yield from rec(0,n,[])
cells=cell_list()
t0=time.time()
for n in [3,4,5]:
    ps=list(profiles(n))
    print("n",n,"profiles",len(ps),"cells",len(cells),flush=True)
    worst=(10,None)
    hard=0
    for idx,p in enumerate(ps):
        for lam,mu,op in cells:
            m0=build_model(p,lam,mu,op,False)
            lb0,res=solve(m0)
            if lb0 is None:
                print("LP fail",p,lam,mu,op); continue
            if lb0<worst[0]: worst=(lb0,(p,lam,mu,op))
            if lb0< -1: hard+=1
    print("n",n,"worst LP0",worst,"hard",hard,"time",time.time()-t0,flush=True)
