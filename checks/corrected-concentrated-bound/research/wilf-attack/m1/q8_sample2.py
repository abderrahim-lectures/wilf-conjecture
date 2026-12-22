from q8_conc_lp import build_model, solve, cell_list, branch_solve
import random,time,sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def profiles(n):
    def rec(pos,rem,cur):
        if pos==7:
            if rem==0: yield tuple(cur)
            return
        lo=1 if pos==0 else 0
        for v in range(lo,rem+1):
            yield from rec(pos+1,rem-v,cur+[v])
    yield from rec(0,n,[])
cells=cell_list()
for n in [5,6,7,8]:
    ps=list(profiles(n))
    print("n",n,"num profiles",len(ps),flush=True)
    sample=random.sample(ps,min(len(ps),15))
    worst=(10,None); hard=0; fails=0
    t0=time.time()
    for p in sample:
        for lam,mu,op in random.sample(cells,min(len(cells),12)):
            m0=build_model(p,lam,mu,op,False)
            lb0,res=solve(m0)
            if lb0 is not None and lb0>=-1: val=lb0
            else:
                m1=build_model(p,lam,mu,op,True)
                lb,nodes,best=branch_solve(m1,target=-1.0,maxnodes=200)
                hard+=1
                if lb is None: fails+=1; val=-999
                else: val=lb
            if val<worst[0]: worst=(val,(p,lam,mu,op,lb0))
    print("n",n,"worst",worst,"hard",hard,"fails",fails,"time",time.time()-t0,flush=True)
