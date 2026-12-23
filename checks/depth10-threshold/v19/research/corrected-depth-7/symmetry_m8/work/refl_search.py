import sys
from fractions import Fraction as F
sys.path.insert(0,'../../../research/corrected-depth-6/farey_m7/code')
import typewindow as TW
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import numpy as np

def solve_float(m):
    rows=m['rows']; N=m['N']; nr=len(rows)
    data=[];ri=[];ci=[];ub=np.zeros(nr)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): ri.append(i);ci.append(k);data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nr,N)).tocsc()
    c=np.array([float(x) for x in m['c']])
    res=linprog(c,A_ub=A,b_ub=ub,bounds=[(0,None)]*N,method='highs')
    return res.fun+m['const'], res

for p,q in [((1,2,0,0,0,0),7),((1,2,0,0,0,0,0),8),((1,3,0,0,0,0,0),8),((2,1,0,0,0,0,0),8)]:
    cache=TW.profile_cache(p,q)
    cells=TW.cells(q)
    # first open cell and its mirror
    c0=next(c for c in cells if c[2])
    c1=(1-c0[1],1-c0[0],True)
    vals=[]
    for c in (c0,c1):
        m=TW.model(p,q,*c,cache=cache)
        v,res=solve_float(m)
        vals.append((c,v,m['N'],len(m['rows']),sum(abs(x)>1e-9 for x in res.x),sum(abs(y)>1e-9 for y in res.ineqlin.marginals)))
    print(p,q,vals)
