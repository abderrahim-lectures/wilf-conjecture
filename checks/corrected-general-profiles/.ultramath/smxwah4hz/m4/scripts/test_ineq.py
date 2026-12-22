import sys, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from q9base import build_model
import ineq9 as AI

def solve_rows(m, rows):
    N=m['N']
    if N==0:
        return float(m['const']), []
    M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None, None
    return float(m['const'])+res.fun, res.x

def check(p,ls,ms,op, which='all'):
    lam=F(ls); mu=F(ms)
    m=build_model(p,lam,mu,bool(op),with_C=False)
    rows=list(m['rows'])
    extra=[]
    extra += AI.add_sameC_rows(m)
    extra += AI.add_fixedC_rows(m)
    extra += AI.add_SC_rows(m)
    v0,_=solve_rows(m,rows)
    v1,_=solve_rows(m,rows+extra)
    return v0,v1,len(extra)

cases = [
    ((2,1,0,0,0,0,0), '0','1/8',1),
    ((2,1,0,0,0,0,0), '1/8','1/8',0),
    ((2,1,0,0,0,0,0), '1/8','1/7',1),
    ((2,1,0,0,0,0,0), '1/7','1/7',0),
    ((3,1,0,0,0,0,0), '0','1/8',1),
    ((3,1,0,0,0,0,0), '0','0',0),
    ((4,1,0,0,0,0,0), '0','1/8',1),
    ((4,1,0,0,0,0,0), '0','0',0),
    ((5,1,0,0,0,0,0), '0','1/8',1),
    ((5,1,0,0,0,0,0), '0','0',0),
    ((3,2,0,0,0,0,0), '0','1/8',1),
    ((4,2,0,0,0,0,0), '0','1/8',1),
    ((1,2,0,0,0,0,0), '3/7','3/7',0),
    ((3,0,1,0,0,0,0), '0','1/8',1),
]
for p,ls,ms,op in cases:
    t0=time.time(); v0,v1,ne=check(p,ls,ms,op); dt=time.time()-t0
    print(p,ls,ms,op,'plain',v0,'+ineq',v1,'extra rows',ne,'time %.2f'%dt, flush=True)
