import json, time, sys
from fractions import Fraction as F
from collections import Counter
from model2 import build2
import numpy as np
from scipy.optimize import linprog

def solve(m):
    N=m['TOT']; M=len(m['rows'])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(m['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    bnds=[(None if lo is None else float(lo), None if hi is None else float(hi)) for lo,hi in m['bounds']]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bnds,method='highs')
    if not res.success: return None, None
    return float(m['const'])+res.fun, res

if __name__=='__main__':
    cases=[((2,1,0,0,0,0,0),'0','1/8',1),
           ((3,1,0,0,0,0,0),'0','1/8',1),
           ((5,1,0,0,0,0,0),'0','1/8',1),
           ((3,2,0,0,0,0,0),'0','1/8',1),
           ((4,2,0,0,0,0,0),'0','1/8',1),
           ((1,2,0,0,0,0,0),'2/5','3/7',1),
           ((5,1,0,0,0,0,0),'1/8','1/8',0),
           ((7,1,0,0,0,0,0),'0','1/8',1)]
    for p,ls,ms,op in cases:
        lam=F(ls); mu=F(ms)
        t0=time.time(); m=build2(p,lam,mu,bool(op)); v,x=solve(m); dt=time.time()-t0
        print(p,ls,ms,op,'TOT',m['TOT'],'rows',len(m['rows']),'LP',v,'time %.2f'%dt,flush=True)
