import sys, os
from fractions import Fraction as F
sys.path.insert(0,'../../../research/corrected-depth-6/farey_m7/code')
import typewindow as TW
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def solve_full(m):
    rows=m['rows']; N=m['N']; nr=len(rows)
    data=[];ri=[];ci=[];ub=np.zeros(nr)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items():
            ri.append(i);ci.append(k);data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nr,N)).tocsc()
    c=np.array([float(x) for x in m['c']])
    res=linprog(c,A_ub=A,b_ub=ub,bounds=[(0,None)]*N,method='highs')
    return res

def rat(x, maxden=10**9):
    return F(x).limit_denominator(maxden)

def exact_check(m,res):
    rows=m['rows']; N=m['N']; c=m['c']
    x=[rat(v) for v in res.x]
    y=[rat(v) for v in res.ineqlin.marginals]
    # primal feasibility
    for i,(d,u) in enumerate(rows):
        assert sum(v*x[k] for k,v in d.items()) <= u, ('primal',i)
    assert all(v>=0 for v in x)
    # dual feasibility y<=0, A^T y <= c
    assert all(v<=0 for v in y)
    for k in range(N):
        lhs=sum(v*y[i] for i,(d,u) in enumerate(rows) if k in d for v in [d[k]])
        assert lhs <= c[k], ('dual',k,lhs,c[k])
    objp=m['const']+sum(c[k]*x[k] for k in range(N))
    objd=m['const']+sum(y[i]*rows[i][1] for i in range(len(rows)))
    return objp,objd,objp==objd

p=(1,3,0,0,0,0,0); q=8
cache=TW.profile_cache(p,q)
for c in [(F(0),F(1,7),True),(F(6,7),F(1),True)]:
    m=TW.model(p,q,*c,cache=cache)
    res=solve_full(m)
    op,od,ok=exact_check(m,res)
    print(c,'N',m['N'],'rows',len(m['rows']),'float',res.fun+m['const'],'exact primal',op,'dual',od,'match',ok)
    print('  x', [(m['vars'][i], v) for i,v in enumerate(res.x) if abs(v)>1e-9][:10])
    print('  xlen',sum(1 for v in res.x if abs(v)>1e-9),'ylen',sum(1 for v in res.ineqlin.marginals if abs(v)>1e-9))
