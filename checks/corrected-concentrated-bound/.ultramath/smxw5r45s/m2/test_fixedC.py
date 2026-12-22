import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/scripts')
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog
from q8model import build_model, Q
import sameC_scan as SC

def add_fixedC_rows(model):
    """Unconditional linear (C) rows from a fixed primitive stratum A_{u,1}, b_u>=1:
       |V| + sum_{l=t}^{min(q,u+v-2)} beta_{l,t} <= B_t
       for every stratum V=(v,s), s>=1, t=1+s<=q."""
    rows=[]; n=model['n']; b=model['b']; types=model['types']; vars_=model['vars']
    bv={}
    for i,(ti,jj) in enumerate(vars_):
        r=types[ti][0]; bv.setdefault((r,jj),[]).append(i)
    fixed=[u for u in sorted(b) if b[u]>=1]
    for u in fixed:
        for s in range(1,Q):
            t=1+s
            if t>Q: continue
            Bt=comb(n+t-2,t)
            # s=1: V primitive stratum v with b_v>0
            if s==1:
                for v in sorted(b):
                    d={}
                    for l in range(t, min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get((t,l),[])
                    # fix bug below
                    d={}
                    for l in range(t, min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    rows.append((d, F(Bt - b[v])))
            else:
                for v in range(s,Q+1):
                    if not bv.get((s,v)): continue
                    d={}
                    for i in bv[(s,v)]: d[i]=d.get(i,0)+1
                    for l in range(t, min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    rows.append((d, F(Bt)))
    return rows

def solve(p,lam,mu,op):
    m=build_model(p,lam,mu,op,with_C=False)
    N=m['N']
    rows=SC.add_sameC_rows(m)+add_fixedC_rows(m)
    c=np.array([float(x) for x in m['c']]); const=float(m['const'])
    A=np.zeros((len(rows),N)); bb=np.zeros(len(rows))
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    return const+res.fun if res.success else None

bad=[((4,1,0,0,0,0),F(0),F(1,7),True),
     ((3,1,0,0,0,0),F(0),F(1,7),True),
     ((5,1,0,0,0,0),F(0),F(1,7),True),
     ((2,1,0,0,0,0),F(0),F(1,7),True),
     ((1,2,0,0,0,0),F(1,4),F(2,7),True),
     ((1,2,0,0,0,0),F(2,7),F(2,7),False),
     ((1,2,0,0,0,0),F(2,7),F(1,3),True),
     ((3,1,0,0,0,0),F(0),F(0),False),
     ((2,1,0,0,0,0),F(1,4),F(2,7),True)]
for p,l,mu,op in bad:
    print(p,l,mu,op, solve(p,l,mu,op))
