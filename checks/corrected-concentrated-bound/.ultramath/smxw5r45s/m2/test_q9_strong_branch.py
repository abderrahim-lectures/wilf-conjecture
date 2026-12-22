import sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from q9model import build_model, cell_list, Kfun
import add_ineq9 as AI

def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def build_strong(p,lam,mu,op):
    m=build_model(p,lam,mu,op,with_C=True)
    m['const_strong']=float(F(Kfun(sum(p),9)))
    m['c_strong']=np.array([float(F(c)-F(lam)) for c in m['c']])
    rows=ext_rows(m)
    return m,rows

def solve_float(m,rows,fixed):
    N=m['N']; TOT=m['TOT']; c=m['c_strong']; M=len(rows)
    A=np.zeros((M,TOT)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    bounds=[(0,None)]*TOT
    for z,val in fixed.items(): bounds[N+z]=(val,val)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return m['const_strong']+res.fun,res

def branch(p,lam,mu,op,target=-1.0,maxnodes=5000):
    m,rows=build_strong(p,lam,mu,op); N=m['N']; P=m['P']; nodes=[0]; leaves=[0]
    def rec(fixed):
        nodes[0]+=1
        if nodes[0]>maxnodes: return None
        lb,res=solve_float(m,rows,fixed)
        if lb is None: return None
        if lb>=target: leaves[0]+=1; return lb
        frac=None
        for z in range(P):
            if z not in fixed:
                val=res.x[N+z]
                if 1e-6<val<1-1e-6: frac=z; break
        if frac is None:
            for z in range(P):
                if z not in fixed: frac=z; break
        if frac is None: return lb
        l0=rec({**fixed,frac:0}); l1=rec({**fixed,frac:1})
        if l0 is None or l1 is None: return None
        return min(l0,l1)
    val=rec({})
    return val,nodes[0],leaves[0],P

if __name__=='__main__':
    tests=[((6,0,0,0,0,0,0),F(0),F(0),False),
           ((6,0,0,0,0,0,0),F(1,3),F(1,3),False),
           ((5,0,0,0,0,0,0),F(1,4),F(1,4),False),
           ((4,0,0,0,0,0,0),F(1,4),F(1,4),False),
           ((3,0,0,0,0,0,0),F(0),F(0),False),
           ((7,0,0,0,0,0,0),F(0),F(0),False)]
    for p,l,mu,op in tests:
        v,nodes,leaves,P=branch(p,l,mu,op,maxnodes=3000)
        print(p,l,mu,op,'P',P,'branch strong lb',v,'nodes',nodes,'leaves',leaves,flush=True)
