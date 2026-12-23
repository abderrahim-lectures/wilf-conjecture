import sys, os, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, cells, profile_cache

def solve_milp(m):
    rows=m['rows']; N=m['N']; nr=len(rows)
    if N==0: return float(m['const']), []
    data=[];ri=[];ci=[];ub=np.zeros(nr)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items():
            ri.append(i);ci.append(k);data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nr,N)).tocsc()
    c=np.array([float(x) for x in m['c']])
    res=milp(c, integrality=np.ones(N), bounds=Bounds(np.zeros(N), np.full(N, np.inf)), constraints=LinearConstraint(A, np.full(nr,-np.inf), ub))
    if not res.success: return None,None
    return float(m['const'])+res.fun, res.x

def prof(q,a,b,n):
    p=[0]*(q-1); p[0]=a+1; p[1]=b; return tuple(p)

for q in [5]:
    for a in range(0,4):
        b=3-a; p=prof(q,a,b,4); cache=profile_cache(p,q)
        print('=== q',q,'a,b',a,b)
        for (lam,mu,openf) in cells(q):
            m=model(p,q,lam,mu,openf,cache=cache)
            t0=time.time()
            val,x=solve_milp(m)
            print(f' cell [{lam},{mu}] open={openf} N={m["N"]} milp={val} time={time.time()-t0:.2f}')
