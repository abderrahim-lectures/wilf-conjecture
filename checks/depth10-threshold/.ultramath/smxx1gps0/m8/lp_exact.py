from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from ct_lp import build_lp

def frac(x, maxden=10**9):
    return F(float(x)).limit_denominator(maxden)

def verify_profile(q,p,verbose=False):
    import sys
    sys.path.insert(0,'.')
    from ct_lp import build_lp
    vars,types,c,A,bvec,base=build_lp(q,p)
    nv=len(vars)
    if nv==0:
        return F(base), None
    res=linprog(c,A_ub=A,b_ub=bvec,bounds=(0,None),method='highs')
    assert res.success
    # primal
    x=res.x
    xf=[frac(v) for v in x]
    # dual for A_ub x <= b_ub: res.ineqlin.marginals should be <=0 for min
    y=res.ineqlin.marginals
    yf=[frac(v) for v in y]
    # check primal feasibility exact
    okx=all(v>=0 for v in xf)
    if okx and A.shape[0]>0:
        for i in range(A.shape[0]):
            s=sum(F(int(A[i,j]))*xf[j] for j in range(nv) if A[i,j]!=0)
            if s>F(int(bvec[i])):
                okx=False
                if verbose: print('primal fail row',i,s,bvec[i])
                break
    okd=all(v<=0 for v in yf)
    if okd:
        for j in range(nv):
            s=sum(F(int(A[i,j]))*yf[i] for i in range(A.shape[0]) if A[i,j]!=0)
            if s>F(int(c[j])):
                okd=False
                if verbose: print('dual fail var',j,s,c[j])
                break
    objx=F(base)+sum(F(int(c[j]))*xf[j] for j in range(nv))
    objd=F(base)+sum(F(int(bvec[i]))*yf[i] for i in range(A.shape[0]))
    if verbose: print('objx',objx,'objd',objd,'okx',okx,'okd',okd,'fun',res.fun,'base',base)
    if okx and okd and objx==objd:
        return objx, (xf,yf)
    return None, (objx,objd,okx,okd)

if __name__=='__main__':
    for q,p in [(10,[1,2,0,0,0,0,0,0,0]),(10,[1,3,0,0,0,0,0,0,0])]:
        v,info=verify_profile(q,p,verbose=True)
        print(v)
