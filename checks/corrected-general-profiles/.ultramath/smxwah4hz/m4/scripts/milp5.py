import json, time, sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from model5 import build5

def solve_milp(m, tl=15):
    N=m['TOT']; M=len(m['rows'])
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(m['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in m['c']])
    lo=np.array([(-1e9 if l is None else float(l)) for l,h in m['bounds']])
    hi=np.array([(1e9 if h is None else float(h)) for l,h in m['bounds']])
    integ=np.ones(N); integ[m['Ridx']]=0
    res=milp(c=c,constraints=LinearConstraint(A,-np.inf,b),integrality=integ,bounds=Bounds(lo,hi),options={'time_limit':tl})
    return res

if __name__=='__main__':
    rem=json.load(open('rem_model5.json'))
    rem=[x for x in rem if x[0][1:]!=(0,)*6]
    print('cases',len(rem),flush=True)
    for p,ls,ms,op,v in rem[:12]:
        p=tuple(p); lam=F(ls); mu=F(ms)
        m=build5(p,lam,mu,bool(op))
        t0=time.time(); res=solve_milp(m,tl=10); dt=time.time()-t0
        val=None if not res.success else m['const']+res.fun
        print(p,ls,ms,op,'LP',None if v is None else round(v,2),'MILP',res.status,None if val is None else round(val,3),'%.1f'%dt,flush=True)
