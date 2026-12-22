import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/scripts')
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from q8model import build_model

def solve_float(model, fixed):
    N=model['N']; TOT=model['TOT']
    c=np.array([float(x) for x in model['c']])
    rows=model['rows']; M=len(rows)
    A=np.zeros((M,TOT)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    bounds=[(0,None)]*TOT
    for z,val in fixed.items(): bounds[N+z]=(val,val)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(model['const'])+res.fun,res

def branch_solve(model, target=-1.0, maxnodes=20000):
    N=model['N']; P=model['P']
    nodes=[0]
    def rec(fixed):
        nodes[0]+=1
        if nodes[0]>maxnodes: return None
        lb,res=solve_float(model,fixed)
        if lb is None: return None
        if lb>=target: return lb
        # choose fractional support z
        frac=None
        for z in range(P):
            if z not in fixed:
                val=res.x[N+z]
                if 1e-6<val<1-1e-6:
                    frac=z; break
        if frac is None:
            # all z integral or fixed; if some unfixed z exists but integral at solution,
            # still need to consider both branches? If z is 0/1 at LP optimum and LP is tight, branching could find better;
            # but if LP bound < target, need branch on any unfixed z.
            for z in range(P):
                if z not in fixed:
                    frac=z; break
            if frac is None:
                return lb
        l0=rec({**fixed,frac:0}); l1=rec({**fixed,frac:1})
        if l0 is None or l1 is None: return None
        return min(l0,l1)
    val=rec({})
    return val,nodes[0]

bad=[((4,1,0,0,0,0),F(0),F(1,7),True),
     ((3,1,0,0,0,0),F(0),F(1,7),True),
     ((5,1,0,0,0,0),F(0),F(1,7),True),
     ((2,1,0,0,0,0),F(0),F(1,7),True),
     ((1,2,0,0,0,0),F(1,4),F(2,7),True),
     ((1,2,0,0,0,0),F(2,7),F(2,7),False),
     ((1,2,0,0,0,0),F(2,7),F(1,3),True),
     ((3,1,0,0,0,0),F(0),F(0),False),
     ((2,1,0,0,0,0),F(1,4),F(2,7),True)]
for p,l,mu,op in bad:
    m=build_model(p,l,mu,op,with_C=True)
    lb,nodes=branch_solve(m,target=-1.0,maxnodes=5000)
    print(p,l,mu,op,'P',m['P'],'branch lb',lb,'nodes',nodes,flush=True)
