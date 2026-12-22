import sys
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog
import q9model as QM
import add_ineq9 as AI
from q9model import build_model, cell_list

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def verify_dual_exact(m, rows, ypairs, target=F(-1)):
    acc=[F(0)]*m['N']; dualobj=F(0)
    for ri,ys in ypairs:
        y=F(ys)
        if y>0: return None,('y>0',ri)
        d,ub=rows[ri]; dualobj+=y*F(ub)
        for k,v in d.items(): acc[k]+=F(v)*y
    for k in range(m['N']):
        if acc[k]>F(m['c'][k]): return None,('infeas',k)
    lb=F(m['const'])+dualobj
    return lb, (None if lb>target else ('weak',lb))

def run_case(p,lam,mu,op):
    m=build_model(p,lam,mu,op,with_C=False); N=m['N']; rows=ext_rows(m)
    if N==0:
        return F(m['const'])
    c=np.array([float(x) for x in m['c']]); M=len(rows)
    A=np.zeros((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None
    marg=res.ineqlin.marginals
    for den in [10**9,10**8,10**6,10**4]:
        ypairs=[[i,str(F(float(marg[i])).limit_denominator(den))] for i in range(M) if marg[i]<-1e-11]
        lb,err=verify_dual_exact(m,rows,ypairs)
        if not err: return lb
    return ('err',float(m['const'])+res.fun)

cells=cell_list()
for n in range(3,10):
    p=(n,0,0,0,0,0,0)
    best=None; bad=0
    for lam,mu,op in cells:
        lb=run_case(p,lam,mu,op)
        if lb is None or isinstance(lb,tuple): bad+=1; continue
        if best is None or lb<best[0]: best=(lb,lam,mu,op)
    print('q9 conc n',n,'min',best,'bad',bad,flush=True)
