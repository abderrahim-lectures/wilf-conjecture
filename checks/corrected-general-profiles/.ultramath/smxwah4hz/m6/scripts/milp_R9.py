#!/usr/bin/env python3
import sys,time
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
sys.path.insert(0,'../../../.ultramath/smxw5r45s/m2')
from q9model import build_model, all_profiles, cell_list
import add_ineq9 as AI

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def r9_obj(m):
    n=m['n']; const=F((n-1)*n+comb(n+6,8))
    coeff=[F((n-1)-(n+8) if j==9 else (n-1)) for (ti,j) in m['vars']]
    return const,coeff

def solve_milp(p,lam,mu,op,time_limit=60,with_C=True):
    m=build_model(p,lam,mu,op,with_C=with_C,q=9)
    rows=ext_rows(m); N=m['N']; TOT=m['TOT']; const,coeff=r9_obj(m)
    c=np.array([float(x) for x in coeff]+[0.0]*(TOT-N))
    M=len(rows)
    A=lil_matrix((M,TOT)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    integrality=np.zeros(TOT)
    integrality[:N]=1  # x integer
    if with_C: integrality[N:]=1  # z binary
    bounds=Bounds(np.zeros(TOT), np.concatenate([np.full(N,np.inf), np.ones(m['P'])]))
    res=milp(c, integrality=integrality, bounds=bounds, constraints=LinearConstraint(A.tocsr(), -np.inf, bb), options={'time_limit':time_limit,'mip_rel_gap':0})
    return res,float(const),m

if __name__=='__main__':
    cases=[((1,3,0,0,0,0,0),F(0),F(1,8),True),
           ((2,2,0,0,0,0,0),F(0),F(1,8),True),
           ((3,1,0,0,0,0,0),F(0),F(1,8),True),
           ((1,1,1,1,0,0,0),F(0),F(1,8),True)]
    for p,l,mu,op in cases:
        t=time.time(); res,const,m=solve_milp(p,l,mu,op,time_limit=30,with_C=True)
        val=const+res.fun if res.fun is not None else None
        print(p,l,mu,op,'status',res.status,res.message,'val',val,'time',round(time.time()-t,2),flush=True)
