import sys, time
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from analyze_surv import parse_surv, occ_table, maxflow_bound, closure_check
from sat_proto import solve_feasible
from fractions import Fraction

for t in [27,28,29]:
    for s in parse_surv(f'sq_t{t}.out'):
        if s['kind']=='K5': continue
        q=s['q']; A=s['A']; mu=s['mu']; h=s['h']; lam=[q-a for a in A]+list(mu)
        Delta=2*q+t
        bad=[]
        for m in range(max(20,h+1),60):
            Db=maxflow_bound(lam,q,m)
            if m*Delta < Db*(q+Delta): bad.append((m,Db))
        ok,info=closure_check(q,A,mu)
        hard=[(m,Db) for m,Db in bad if m%3==0 or not ok]
        if not hard: continue
        print(f"t={t} {s['kind']} q={q} A={A} mu={mu} h={h} closure={ok}")
        for (m,Db) in hard:
            t0=time.time(); nSAT=0; maxD=-1; bestrho=None; worstmargin=None
            for rho in range(m-1):
                sat,res,err=solve_feasible(q,lam,m,rho)
                if sat:
                    nSAT+=1
                    D=res[1]
                    if D>maxD: maxD=D; bestrho=rho
                    # margin W = m*Delta + rho - D*(q+Delta)
                    margin=m*Delta+rho-D*(q+Delta)
                    if worstmargin is None or margin<worstmargin[0]: worstmargin=(margin,rho,D)
            print(f"   m={m} Db={Db} allowedD={Fraction(m*Delta,q+Delta)} SAT_rho={nSAT}/{m-1} maxD={maxD} worstmargin={worstmargin} time={round(time.time()-t0,2)}")
