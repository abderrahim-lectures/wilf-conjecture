import sys, time
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lp_q8_general import *
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def solve_S(model):
    N=model['N']
    if N==0:
        class R: pass
        r=R(); r.success=True; r.fun=0.0; return r
    rows=model['rows']; A=np.zeros((len(rows),N)); ub=np.zeros(len(rows))
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        ub[i]=float(u)
    res=linprog(model['c'],A_ub=A,b_ub=ub,bounds=[(0,None)]*N,method='highs')
    return res

if __name__=='__main__':
    n=int(sys.argv[1]); q=8
    t0=time.time(); neg=[]; cnt=0
    for p in profiles(n,q,pq_zero=True):
        Lp=sum((j-1)*p[j-1] for j in range(1,q))
        S0=Kfun(q,n)-n*Lp
        for lam,mu,op in cell_list(q):
            m=build_model(q,n,p,lam,mu,op,use_scale=True)
            res=solve_S(m)
            if not res.success: print('FAIL',p,lam,mu,op); continue
            S=S0+res.fun
            cnt+=1
            if S < -1e-6:
                neg.append((S,p,str(lam),str(mu),op))
    neg.sort(key=lambda x:x[0])
    print('n',n,'cases',cnt,'negative strong LP',len(neg),'time',round(time.time()-t0,1))
    for x in neg[:10]: print('  ',x)
