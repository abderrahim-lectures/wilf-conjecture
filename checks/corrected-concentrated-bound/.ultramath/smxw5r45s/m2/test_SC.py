import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/scripts')
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog
from q8model import build_model, Q
import sameC_scan as SC
import test_fixedC as TF

def add_SC_rows(model):
    """Scaling inequalities (SC): beta_{u,r}+T_{kr} <= B_{kr}
       for r>=2, u in [r,q], k>=2, kr<=q, k(u-1)+1>q."""
    rows=[]; n=model['n']; types=model['types']; vars_=model['vars']
    bv={}
    for i,(ti,jj) in enumerate(vars_):
        r=types[ti][0]; bv.setdefault((r,jj),[]).append(i)
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            for k in range(2,Q+1):
                kr=k*r
                if kr>Q: break
                if k*(u-1)+1<=Q: continue
                Bkr=comb(n+kr-2,kr)
                d={}
                for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                for j in range(kr,Q+1):
                    for i in bv.get((kr,j),[]): d[i]=d.get(i,0)+1
                rows.append((d,F(Bkr)))
    return rows

def solve(p,lam,mu,op,which):
    m=build_model(p,lam,mu,op,with_C=False)
    N=m['N']
    rows=list(m['rows'])
    if 'same' in which: rows+=SC.add_sameC_rows(m)
    if 'fixed' in which: rows+=TF.add_fixedC_rows(m)
    if 'SC' in which: rows+=add_SC_rows(m)
    c=np.array([float(x) for x in m['c']]); const=float(m['const'])
    A=np.zeros((len(rows),N)); bb=np.zeros(len(rows))
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    return const+res.fun if res.success else None

if __name__=='__main__':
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
    print(p,l,mu,op, 'same+fixed+SC', solve(p,l,mu,op,['same','fixed','SC']), 'SC only', solve(p,l,mu,op,['SC']))