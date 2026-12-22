#!/usr/bin/env python3
import sys,time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
sys.path.insert(0,'../../../.ultramath/smxw5r45s/m2')
from q9model import build_model
import add_ineq9 as AI
def ext_rows(m): return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)
def solve(p,lam,mu,op,use_ext=True,tl=30):
    m=build_model(p,lam,mu,op,with_C=False,q=9)
    rows=ext_rows(m) if use_ext else list(m['rows'])
    N=m['N']
    if N==0: return float(m['const']),m['const'],0
    c=np.array([float(x) for x in m['c']]); M=len(rows)
    A=lil_matrix((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    caps=[m['types'][ti][2] for ti,j in m['vars']]
    # add x<=cap? type rows already enforce sum<=cap, but individual bounds helpful
    bounds=Bounds(np.zeros(N), np.array(caps,dtype=float))
    res=milp(c,integrality=np.ones(N),bounds=bounds,constraints=LinearConstraint(A.tocsr(),-np.inf,bb),options={'time_limit':tl,'mip_rel_gap':0})
    return (float(m['const'])+res.fun if res.fun is not None else None),res.status,res.mip_node_count if hasattr(res,'mip_node_count') else None
cases=[((2,1,0,0,0,0,0),'0','1/8',1),((2,1,0,0,0,0,0),'1/8','1/8',0),
       ((2,1,0,0,0,0,0),'1/8','1/7',1),((2,1,0,0,0,0,0),'1/7','1/7',0),
       ((3,1,0,0,0,0,0),'0','1/8',1),((3,1,0,0,0,0,0),'0','0',0),
       ((4,1,0,0,0,0,0),'0','1/8',1),((4,1,0,0,0,0,0),'0','0',0),
       ((5,1,0,0,0,0,0),'0','1/8',1),((5,1,0,0,0,0,0),'0','0',0),
       ((3,2,0,0,0,0,0),'0','1/8',1),((4,2,0,0,0,0,0),'0','1/8',1)]
for p,ls,ms,op in cases:
    t=time.time(); val,st,nd=solve(p,F(ls),F(ms),bool(op),tl=20)
    print(p,ls,ms,op,'val',val,'status',st,'nodes',nd,'time',round(time.time()-t,2),flush=True)
