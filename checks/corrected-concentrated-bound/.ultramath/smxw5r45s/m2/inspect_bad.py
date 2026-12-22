import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/scripts')
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog
from q8model import build_model, Q
import sameC_scan as SC

def show(p,lam,mu,op):
    m=build_model(p,lam,mu,op,with_C=False)
    N=m['N']
    c=np.array([float(x) for x in m['c']]); const=float(m['const'])
    rows=SC.add_sameC_rows(m); M=len(rows)
    A=np.zeros((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    print("profile",p,"cell",lam,mu,op,"status",res.status,"obj",const+res.fun if res.success else None)
    if not res.success: return
    vars_=m['vars']; types=m['types']
    x=res.x
    ag={}
    for i,val in enumerate(x):
        if val>1e-8:
            ti,j=vars_[i]; r,cnt,cap,S,lo,hi=types[ti]
            # print type
            print(f"  x type r={r} cnt={cnt} cap={cap} S={S} level={j} val={val:.4f}")
            ag[(r,j)]=ag.get((r,j),0)+val
    print(" aggregated beta:")
    for k in sorted(ag): print("   ",k,round(ag[k],4))
    # compute G components
    n=m['n']; Lp=m['Lp']
    print("  n",n,"Lp",Lp,"K",m['const'])
    print("  rows count",len(rows),"N",N)

show((4,1,0,0,0,0),F(0),F(1,7),True)
show((3,1,0,0,0,0),F(0),F(1,7),True)
show((2,1,0,0,0,0),F(0),F(1,7),True)
show((1,2,0,0,0,0),F(1,4),F(2,7),True)
