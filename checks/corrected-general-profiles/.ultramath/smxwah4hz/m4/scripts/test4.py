from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from model4 import build4

def solve_lp(m, tl=None):
    N=m['TOT']; M=len(m['rows'])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(m['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    bnds=[(None if lo is None else float(lo), None if hi is None else float(hi)) for lo,hi in m['bounds']]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bnds,method='highs')
    return (float(m['const'])+res.fun if res.success else None)

def solve_milp(m, tl=15, int_x=True, int_beta=True, int_z=True):
    N=m['TOT']; M=len(m['rows'])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(m['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    lo=np.array([(-1e9 if l is None else float(l)) for l,h in m['bounds']])
    hi=np.array([(1e9 if h is None else float(h)) for l,h in m['bounds']])
    integ=np.zeros(N)
    if int_x: integ[:m['N']]=1
    if int_beta: integ[m['N']:m['N']+m['P']]=1
    if int_z: integ[m['zoff']:m['zoff']+2*m['P']]=1
    res=milp(c=c,constraints=LinearConstraint(A,-np.inf,b),integrality=integ,bounds=Bounds(lo,hi),options={'time_limit':tl})
    return res

cases=[((2,1,0,0,0,0,0),'0','1/8',1),
       ((2,1,0,0,0,0,0),'1/8','1/8',0),
       ((3,1,0,0,0,0,0),'0','1/8',1),
       ((3,1,0,0,0,0,0),'0','0',0),
       ((4,1,0,0,0,0,0),'0','1/8',1),
       ((5,1,0,0,0,0,0),'0','1/8',1),
       ((3,2,0,0,0,0,0),'0','1/8',1),
       ((4,2,0,0,0,0,0),'0','1/8',1),
       ((6,1,0,0,0,0,0),'0','1/8',1),
       ((7,1,0,0,0,0,0),'0','1/8',1)]
for p,ls,ms,op in cases:
    lam=F(ls); mu=F(ms)
    m=build4(p,lam,mu,bool(op))
    v=solve_lp(m)
    res=solve_milp(m,tl=15)
    print(p,ls,ms,op,'LP',None if v is None else round(v,3),'MILP',res.status,(None if not res.success else round(m['const']+res.fun,3)),flush=True)
