#!/usr/bin/env python3
import sys,time
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0,'../../../.ultramath/smxw5r45s/m2')
from q9model import build_model, all_profiles, cell_list
import add_ineq9 as AI

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def r9_obj(m):
    n=m['n']; const=F((n-1)*n+comb(n+6,8))
    coeff=[F((n-1)-(n+8) if j==9 else (n-1)) for (ti,j) in m['vars']]
    return const,coeff

def solve_lp(m,rows,const,coeff,fixed):
    N=m['N']; TOT=m['TOT']; M=len(rows)
    c=np.array([float(x) for x in coeff]+[0.0]*(TOT-N))
    A=np.zeros((M,TOT)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    bounds=[(0,None)]*TOT
    for z,val in fixed.items(): bounds[N+z]=(float(val),float(val))
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(const)+res.fun,res

def bb(p,lam,mu,op,maxnodes=2000,target=-1.0):
    m=build_model(p,lam,mu,op,with_C=True,q=9); rows=ext_rows(m)
    const,coeff=r9_obj(m); N=m['N']; P=m['P']
    cache={}
    nodes=0; leaves=0
    def rec(fixed):
        nonlocal nodes,leaves
        nodes+=1
        if nodes>maxnodes: return None
        lb,res=solve_lp(m,rows,const,coeff,fixed)
        if lb is None: return None
        if lb>=target+1e-9:
            leaves+=1; return lb
        # branch on fractional z; if none, branch first unfixed z
        cand=None; score=-1
        for z in range(P):
            if z in fixed: continue
            v=res.x[N+z]
            fr=min(abs(v),abs(1-v))
            if 1e-6<v<1-1e-6 and fr>score: score=fr; cand=z
        if cand is None:
            for z in range(P):
                if z not in fixed: cand=z; break
        if cand is None: return lb
        l0=rec({**fixed,cand:0}); l1=rec({**fixed,cand:1})
        if l0 is None or l1 is None: return None
        return min(l0,l1)
    val=rec({})
    return val,nodes,leaves,P,N

if __name__=='__main__':
    cases=[((1,3,0,0,0,0,0),F(0),F(1,8),True),
           ((1,3,0,0,0,0,0),F(1,3),F(3,8),True),
           ((2,2,0,0,0,0,0),F(0),F(1,8),True),
           ((3,1,0,0,0,0,0),F(0),F(1,8),True),
           ((1,1,1,1,0,0,0),F(0),F(1,8),True),
           ((2,1,1,0,0,0,0),F(0),F(1,8),True)]
    for p,l,mu,op in cases:
        t=time.time(); r=bb(p,l,mu,op,maxnodes=500)
        print(p,l,mu,op,'->',r,'time',round(time.time()-t,2),flush=True)
