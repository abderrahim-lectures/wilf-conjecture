import sys, time
sys.path.insert(0,'scripts')
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from fractions import Fraction as F
from q8model import build_model, all_profiles

def solve_milp(model, time_limit=60):
    c=np.array([float(x) for x in model['c']]); N=len(c); M=len(model['rows'])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(model['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    integ=np.zeros(N); integ[model['N']:]=1
    res=milp(c,integrality=integ,bounds=Bounds(np.zeros(N),np.full(N,np.inf)),
             constraints=LinearConstraint(A,-np.inf*np.ones(M),b),
             options={'time_limit':time_limit,'mip_rel_gap':0.0})
    return res

badprof=[(1,5,0,0,0,0),(1,6,0,0,0,0),(2,5,0,0,0,0),(2,4,0,0,0,0),(3,4,0,0,0,0),(3,3,0,0,0,0),(1,4,0,0,0,0),(4,3,0,0,0,0),(2,3,0,0,0,0),(4,2,0,0,0,0),(3,2,0,0,0,0),(5,2,0,0,0,0),(1,7,0,0,0,0),(2,6,0,0,0,0),(1,3,0,0,0,0),(5,1,0,0,0,0),(3,5,0,0,0,0),(4,1,0,0,0,0),(1,3,1,0,0,0),(2,2,0,0,0,0),(4,4,0,0,0,0),(6,1,0,0,0,0),(2,2,1,0,0,0),(1,4,1,0,0,0),(3,1,0,0,0,0),(5,3,0,0,0,0),(1,2,1,0,0,0),(1,2,0,0,0,0),(6,2,0,0,0,0),(2,1,1,0,0,0),(5,0,0,0,0,0),(2,3,1,0,0,0),(3,1,1,0,0,0),(2,1,0,0,0,0),(1,1,1,0,0,0),(4,0,0,0,0,0),(7,1,0,0,0,0),(6,0,0,0,0,0),(3,0,0,0,0,0)]
t0=time.time(); nbad=0
for p in badprof:
    m=build_model(p,F(0),F(1),True,with_C=True)
    # note const includes extra=1; strong gap LB = value-1; need >-1 -> value>0
    res=solve_milp(m)
    val=float(m['const'])+res.fun if res.fun is not None else None
    if val is None or val<=0+1e-6:
        print('MILP <=0',p,res.status,val); nbad+=1
    else:
        pass
    if res.status!=0: print('status',p,res.status,res.message)
print('done',len(badprof),'bad',nbad,'time',time.time()-t0)
