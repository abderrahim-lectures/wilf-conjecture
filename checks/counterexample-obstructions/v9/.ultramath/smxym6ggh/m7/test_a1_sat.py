import sys, time
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from enum_a1 import enum
from analyze_surv import maxflow_bound, closure_check
from sat_proto import solve_feasible

for t in [27,28,29]:
    surv=enum(t)
    tot=0; satcases=[]
    t0=time.time()
    for s in surv:
        q=s['q']; A=s['A']; mu=s['mu']; h=s['h']; lam=[q-a for a in A]+list(mu); Delta=2*q+t
        ok,info=closure_check(q,A,mu)
        assert ok,(t,q,A,mu)
        badflow=[]
        for m in range(max(20,h+1),80):
            Db=maxflow_bound(lam,q,m)
            if m*Delta < Db*(q+Delta): badflow.append((m,Db))
        hardm=[(m,Db) for m,Db in badflow if m%3==0]
        for m,Db in hardm:
            tot+=1
            nSAT=0; maxD=-1; worst=None
            for rho in range(m-1):
                sat,res,err=solve_feasible(q,lam,m,rho)
                if sat:
                    nSAT+=1; D=res[1]; maxD=max(maxD,D)
                    margin=m*Delta+rho-D*(q+Delta)
                    if worst is None or margin<worst[0]: worst=(margin,rho,D)
            if nSAT>0: satcases.append((q,A,mu,m,Db,nSAT,maxD,worst))
    print(f"t={t}: hard (shape,m)={tot} SATcases={len(satcases)} time={round(time.time()-t0,1)}")
    for sc in satcases[:10]: print("   SAT",sc)
