import sys, os, time
from fractions import Fraction as F
from math import comb
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-general-q10/m6_ext/scripts')
import model_all as M
sys.path.insert(0,"/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-general-q10/m6_ext/scripts")
from gen_q_certs import solve_float
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def stats(q,n,p):
    cells=M.cell_list(q)
    shift=M.Phi(q,n)-Bfun(q,n)
    target=F(-1)-shift
    vals=[]; sizes=[]; t0=time.time()
    for lam,mu,op in cells:
        model=M.build_all(p,lam,mu,op,q)
        sizes.append((model['N'],len(model['rows'])))
        v,marg=solve_float(model)
        vals.append((v,lam,mu,op))
    t=time.time()-t0
    mn=min(vals,key=lambda x: (x[0] if x[0] is not None else 1e99))
    print('q',q,'n',n,'p',p,'time %.2f'%t,'Nrange',min(s[0] for s in sizes),max(s[0] for s in sizes),'Rrange',min(s[1] for s in sizes),max(s[1] for s in sizes))
    print(' min LB float',mn, 'target',float(target),'minus target', (mn[0]-float(target)) if mn[0] is not None else None)

q=11; n=11
profiles=[(1,0,0,0,0,0,0,0,0,10),(1,0,0,0,0,0,0,0,10,0),(11,0,0,0,0,0,0,0,0,0),(6,5,0,0,0,0,0,0,0,0),(1,10,0,0,0,0,0,0,0,0),(2,0,0,0,0,0,0,0,9,0)]
for p in profiles:
    stats(q,n,p)
