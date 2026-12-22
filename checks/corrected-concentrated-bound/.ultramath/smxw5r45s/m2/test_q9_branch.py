import sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from q9model import build_model
import add_ineq9 as AI

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def solve_float(m,rows,fixed):
    N=m['N']; TOT=m['TOT']; c=np.array([float(x) for x in m['c']])
    M=len(rows)
    A=np.zeros((M,TOT)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    bounds=[(0,None)]*TOT
    for z,val in fixed.items(): bounds[N+z]=(val,val)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(m['const'])+res.fun,res

def branch(p,lam,mu,op,target=-1.0,maxnodes=2000):
    m=build_model(p,lam,mu,op,with_C=True)
    rows=ext_rows(m)
    N=m['N']; P=m['P']; nodes=[0]; leaves=[0]
    def rec(fixed):
        nodes[0]+=1
        if nodes[0]>maxnodes: return None
        lb,res=solve_float(m,rows,fixed)
        if lb is None: return None
        if lb>=target:
            leaves[0]+=1; return lb
        frac=None
        for z in range(P):
            if z not in fixed:
                val=res.x[N+z]
                if 1e-6<val<1-1e-6: frac=z; break
        if frac is None:
            for z in range(P):
                if z not in fixed: frac=z; break
        if frac is None:
            return lb
        l0=rec({**fixed,frac:0}); l1=rec({**fixed,frac:1})
        if l0 is None or l1 is None: return None
        return min(l0,l1)
    val=rec({})
    return val,nodes[0],leaves[0],P

bad=[((3,0,0,0,0,0,0),F(0),F(0),False),
     ((4,0,0,0,0,0,0),F(0),F(0),False),
     ((5,0,0,0,0,0,0),F(0),F(0),False),
     ((5,0,0,0,0,0,0),F(0),F(1,8),True),
     ((6,0,0,0,0,0,0),F(0),F(0),False),
     ((6,0,0,0,0,0,0),F(0),F(1,8),True)]
for p,l,mu,op in bad:
    val,nodes,leaves,P=branch(p,l,mu,op,maxnodes=5000)
    print(p,l,mu,op,'P',P,'branch lb',val,'nodes',nodes,'leaves',leaves,flush=True)
