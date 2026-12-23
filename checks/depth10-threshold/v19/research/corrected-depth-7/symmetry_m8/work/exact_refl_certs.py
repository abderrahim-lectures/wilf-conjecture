import sys, json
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
        for k,v in d.items(): ri.append(i);ci.append(k);data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nr,N)).tocsc()
    c=np.array([float(x) for x in m['c']])
    return linprog(c,A_ub=A,b_ub=ub,bounds=[(0,None)]*N,method='highs')

def rat(x,maxden=10**12): return F(x).limit_denominator(maxden)

def cert(m,res):
    x=[rat(v) for v in res.x]; y=[rat(v) for v in res.ineqlin.marginals]
    rows=m['rows']; c=m['c']; N=m['N']
    for i,(d,u) in enumerate(rows):
        assert sum(v*x[k] for k,v in d.items()) <= u
    assert all(v>=0 for v in x)
    assert all(v<=0 for v in y)
    for k in range(N):
        lhs=sum(d[k]*y[i] for i,(d,u) in enumerate(rows) if k in d)
        assert lhs <= c[k]
    op=m['const']+sum(c[k]*x[k] for k in range(N))
    od=m['const']+sum(y[i]*rows[i][1] for i in range(len(rows)))
    assert op==od
    return op,x,y

for p,q in [((1,2,0,0,0,0),7),((1,3,0,0,0,0,0),8)]:
    cache=TW.profile_cache(p,q)
    c0=next(c for c in TW.cells(q) if c[2])
    c1=(1-c0[1],1-c0[0],True)
    print('PROFILE',p,q,'cells',c0,c1)
    for c in (c0,c1):
        m=TW.model(p,q,*c,cache=cache)
        res=solve_full(m)
        op,x,y=cert(m,res)
        print(' cell',c,'opt',op,'N',m['N'],'rows',len(m['rows']))
        print('  x nonzero',[(m['vars'][k],str(x[k])) for k in range(m['N']) if x[k]!=0])
        print('  y nonzero',[(i,str(y[i])) for i in range(len(y)) if y[i]!=0])
