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
def fr(f): return [f.numerator,f.denominator]

cases=[]
for p,q in [((1,2,0,0,0,0),7),((1,3,0,0,0,0,0),8)]:
    cache=TW.profile_cache(p,q)
    c0=next(c for c in TW.cells(q) if c[2])
    c1=(1-c0[1],1-c0[0],True)
    for c in (c0,c1):
        m=TW.model(p,q,*c,cache=cache)
        res=solve_full(m)
        x=[rat(v) for v in res.x]; y=[rat(v) for v in res.ineqlin.marginals]
        rows=m['rows']; cc=m['c']; N=m['N']
        assert all(sum(v*x[k] for k,v in d.items())<=u for d,u in rows)
        assert all(v>=0 for v in x) and all(v<=0 for v in y)
        assert all(sum(d[k]*y[i] for i,(d,u) in enumerate(rows) if k in d)<=cc[k] for k in range(N))
        op=m['const']+sum(cc[k]*x[k] for k in range(N))
        od=m['const']+sum(y[i]*rows[i][1] for i in range(len(rows)))
        assert op==od
        cases.append({
          'profile':list(p),'q':q,'cell':[fr(c[0]),fr(c[1]),bool(c[2])],
          'N':N,'rows':len(rows),'const':fr(m['const']),'optimum':fr(op),
          'primal':[[k,fr(x[k])] for k in range(N) if x[k]!=0],
          'dual':[[i,fr(y[i])] for i in range(len(rows)) if y[i]!=0],
          'vars':[[list(m['vars'][k][0]) if False else m['vars'][k][0], m['vars'][k][1]] for k in range(N)],
        })
print(json.dumps(cases,indent=1))
