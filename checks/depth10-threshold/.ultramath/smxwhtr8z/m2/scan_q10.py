import sys, time, random
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from qmodel10 import *

Q=10
def float_val(model):
    N=model['N']; const=float(model['const'])
    if N==0: return const
    rows=model['rows']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in model['cvec']])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None
    return const+res.fun

if __name__=='__main__':
    q=Q; cells=cell_list(q)
    print('cells',len(cells))
    # test several profiles across n=3..9 at a few cells
    tests=[]
    for n in range(3,10):
        ps=list(all_profiles(n,q))
        # step profiles and random
        random.seed(1)
        sample=ps[:3]+random.sample(ps,min(5,len(ps)))
        for p in sample:
            for cell in [cells[0],cells[len(cells)//4],cells[len(cells)//2],cells[-1]]:
                tests.append((p,cell,n))
    print('tests',len(tests))
    t0=time.time(); worst=None; bad=[]
    for p,(lam,mu,op),n in tests:
        m=build_exact(p,lam,mu,op,q)
        v=float_val(m)
        shift=Phi(q,n)-Bfun(q,n)
        lb=v+shift if v is not None else None
        if lb is None or lb<=-1: bad.append((n,p,str(lam),str(mu),op,v,lb))
        if worst is None or (lb is not None and lb<worst[0]): worst=(lb,n,p,str(lam),str(mu),op,v,shift)
    print('done',time.time()-t0,'worst',worst,'bad',len(bad))
    for x in bad[:10]: print('BAD',x)
