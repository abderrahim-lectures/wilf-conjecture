import sys, time, json, hashlib, gzip, os, tarfile, io
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from analyze_surv import parse_surv, maxflow_bound, closure_check
from enum_a1 import enum as enum_a1
from sat_kunz import build_cnf, solve_feasible

def sat_needed_cases(t):
    """Return list of (origin, q, A, mu, m, info) that need SAT feasibility UNSAT.
       Survival shape killed by flow if m*Delta >= Db*(q+Delta).
       If closure holds and m%3!=0, killed by order-3 closure.
       Otherwise need SAT."""
    out=[]
    # smallq non-K5 survivors
    for s in parse_surv(os.path.join(HERE, f'sq_t{t}.out')):
        if s['kind']=='K5': continue
        q=s['q']; A=s['A']; mu=s['mu']; h=s['h']; lam=[q-a for a in A]+list(mu); Delta=2*q+t
        ok,info=closure_check(q,A,mu)
        for m in range(max(20,h+1),200):
            Db=maxflow_bound(lam,q,m)
            if m*Delta < Db*(q+Delta):
                if ok and m%3!=0: continue
                out.append(('smallq_'+s['kind'],q,A,mu,m,Db))
    # A1=1 k=3 dominance-failing survivors
    for s in enum_a1(t):
        q=s['q']; A=s['A']; mu=s['mu']; h=s['h']; lam=[q-a for a in A]+list(mu); Delta=2*q+t
        ok,info=closure_check(q,A,mu)
        for m in range(max(20,h+1),200):
            Db=maxflow_bound(lam,q,m)
            if m*Delta < Db*(q+Delta):
                if ok and m%3!=0: continue
                out.append(('A1_k3',q,A,mu,m,Db))
    return out

if __name__=='__main__':
    allcases=[]
    for t in [27,28,29]:
        cs=sat_needed_cases(t)
        print(f"t={t}: SAT cases (shape,m) = {len(cs)}")
        for c in cs: print("  ",c)
        allcases += [(t,)+c for c in cs]
    print("TOTAL shape-m cases",len(allcases),"rho solves",sum(c[5]-1 for c in allcases))
