import sys, os, time, random
from fractions import Fraction as F
from math import comb
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-general-q10/m6_ext/scripts')
import model_all as M
from gen_q_certs import solve_float
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def rand_prof(q,n):
    # p_1..p_{q-2} sum n, p_1>=1
    p=[0]*(q-1)
    p[0]=1; rem=n-1
    while rem>0:
        j=random.randrange(0,q-2)
        p[j]+=1; rem-=1
    return tuple(p)

def evalprof(q,n,p,cells,verbose=False):
    shift=M.Phi(q,n)-Bfun(q,n)
    mn=1e99; arg=None; tb=0; ts=0; sizes=[]
    for lam,mu,op in cells:
        t0=time.time(); model=M.build_all(p,lam,mu,op,q); tb+=time.time()-t0
        t0=time.time(); v,marg=solve_float(model); ts+=time.time()-t0
        sizes.append(model['N'])
        if v is not None and v<mn: mn=v; arg=(lam,mu,op)
    if verbose: print('q',q,'n',n,'p',p,'minLB',mn,'at',arg,'tb %.2f ts %.2f'%(tb,ts),'Nmax',max(sizes))
    return mn,arg
if __name__=='__main__':
    q=11; n=11; cells=M.cell_list(q)
    random.seed(0)
    best=(1e99,None)
    t0=time.time()
    for it in range(20):
        p=rand_prof(q,n)
        mn,arg=evalprof(q,n,p,cells)
        if mn<best[0]: best=(mn,p,arg); print('new best',best)
    print('20 profiles time',time.time()-t0)
