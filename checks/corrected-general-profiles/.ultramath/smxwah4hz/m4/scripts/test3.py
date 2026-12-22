from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from model3 import build3

def solve_lp(m):
    N=m['TOT']; M=len(m['rows'])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(m['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    bnds=[(None if lo is None else float(lo), None if hi is None else float(hi)) for lo,hi in m['bounds']]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bnds,method='highs')
    return (float(m['const'])+res.fun if res.success else None), (res.x if res.success else None)

def solve_milp(m, int_beta=True, int_z=True):
    N=m['TOT']; M=len(m['rows'])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(m['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    lo=np.array([(-1e9 if l is None else float(l)) for l,h in m['bounds']])
    hi=np.array([(1e9 if h is None else float(h)) for l,h in m['bounds']])
    integ=np.zeros(N)
    if int_beta: integ[m['N']:m['N']+m['P']]=1
    if int_z: integ[m['zoff']:m['zoff']+m['P']]=1
    res=milp(c=c,constraints=LinearConstraint(A,-np.inf,b),integrality=integ,bounds=Bounds(lo,hi),options={'time_limit':30})
    return res

cases=[((2,1,0,0,0,0,0),'0','1/8',1),
       ((2,1,0,0,0,0,0),'1/8','1/8',0),
       ((3,1,0,0,0,0,0),'0','1/8',1),
       ((3,1,0,0,0,0,0),'0','0',0),
       ((5,1,0,0,0,0,0),'0','1/8',1),
       ((3,2,0,0,0,0,0),'0','1/8',1),
       ((4,2,0,0,0,0,0),'0','1/8',1),
       ((4,1,0,0,0,0,0),'0','1/8',1),
       ((6,1,0,0,0,0,0),'0','1/8',1)]
import sys
for p,ls,ms,op in cases:
    lam=F(ls); mu=F(ms)
    m=build3(p,lam,mu,bool(op),with_C=True)
    v,x=solve_lp(m)
    res=solve_milp(m)
    print(p,ls,ms,op,'LP',None if v is None else round(v,3),'MILP',res.status, (m['const']+res.fun if res.success else None),'time?',flush=True)
