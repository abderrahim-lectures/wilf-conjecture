import sys, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from q8model import *

def solve_float_dual(model):
    N=len(model['c']); const=float(model['const'])
    if N==0: return const, []
    rows=model['rows']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in model['c']])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None, None
    return const+res.fun, res.ineqlin.marginals

def exact_check(model, y):
    # y list Fractions
    N=len(model['c']); M=len(model['rows'])
    acc=[F(0)]*N
    for i,yi in enumerate(y):
        if yi==0: continue
        if yi>0: return None, ('sign',i)
        d,ub=model['rows'][i]
        for k,v in d.items():
            acc[k]+= yi*F(v)
    for k in range(N):
        if acc[k] > model['c'][k]:
            return None, ('infeas',k,acc[k],model['c'][k])
    dual=sum((y[i]*model['rows'][i][1] for i in range(M)),F(0))
    return model['const']+dual, None

def try_dual(model, res_dual, dens=(10**4,10**5,10**6,10**7,10**9)):
    for den in dens:
        y=[F(float(v)).limit_denominator(den) if abs(v)>1e-12 else F(0) for v in res_dual]
        lb,err=exact_check(model,y)
        if lb is not None and lb > -1:
            return y,lb,den
    return None,None,None

if __name__=='__main__':
    cases=[((3,0,0,0,0,0),F(0),F(0),False),
           ((4,1,0,0,0,0),F(1,7),F(1,7),False),
           ((2,1,1,1,1,1),F(3,7),F(1,2),True),
           ((8,0,0,0,0,0),F(1,3),F(2,5),True),
           ((1,1,1,1,1,3),F(0),F(1,7),True)]
    for p,lam,mu,op in cases:
        m=build_model(p,lam,mu,op,with_C=False)
        t0=time.time(); v,yf=solve_float_dual(m)
        if yf is None: print('LP fail',p); continue
        y,lb,den=try_dual(m,yf)
        print(p,lam,op,'float',v,'exact',lb,'den',den,'nonzero',sum(1 for z in (y or []) if z!=0),'time %.3f'%(time.time()-t0))
