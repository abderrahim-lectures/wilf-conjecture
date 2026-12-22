import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from math import comb
from q9model import build_model, cell_list
from scipy.optimize import linprog
import numpy as np

def base_min(p,lam,mu,op):
    m=build_model(p,lam,mu,op,with_C=False)
    # since separable per type, exact min = const + sum_{type} min(0, cap*min coeff)
    # types with vars maybe each type has j range; use coeff at max j (decreasing)
    bytype={}
    for i,(ti,j) in enumerate(m['vars']): bytype.setdefault(ti,[]).append((i,j))
    tot=m['const']
    for ti,T in enumerate(m['types']):
        if ti not in bytype: continue
        # coeff decreasing in j, pick max j
        i,j=max(bytype[ti], key=lambda ij:ij[1])
        c=m['c'][i]
        if c<0: tot+=c*T[2]
    return tot,m

def lp_min(p,lam,mu,op,feat=None):
    m=build_model(p,lam,mu,op,with_C=False)
    rows=list(m['rows'])
    if feat:
        import json
        # import add_ineq9
        sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
        import add_ineq9 as AI
        if 'L' in feat: rows+=AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)
    N=m['N'];
    if N==0: return m['const']
    A=np.zeros((len(rows),N)); bb=np.zeros(len(rows))
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(np.array([float(x) for x in m['c']]),A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    assert res.success,(p,lam,mu,op,res.message)
    return m['const']+res.fun

if __name__=='__main__':
    cells=cell_list()
    bad=[]
    for n in range(3,10):
        for a in range(1,n):
            b=n-a
            p=(a,b,0,0,0,0,0)
            for lam,mu,op in cells:
                bm,_=base_min(p,lam,mu,op)
                if bm<=F(-1):
                    bad.append((n,a,b,str(lam),str(mu),op,bm))
    print('base closed form bad count',len(bad))
    for x in bad[:200]: print(x, 'float',float(x[-1]))
