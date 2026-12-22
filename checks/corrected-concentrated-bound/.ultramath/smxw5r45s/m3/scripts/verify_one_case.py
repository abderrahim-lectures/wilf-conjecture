import sys, numpy as np
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lp_q8_general import *
from fractions import Fraction as F

def exact_rows(model):
    # rows returned already Fractions (except maybe ints converted); normalize
    return [({k:F(v) for k,v in d.items()},F(ub)) for d,ub in model['rows']]

def verify_dual(model,y):
    rows=exact_rows(model); c=[F(x) for x in model['c_exact']]
    if len(y)!=len(rows): return None
    for i,yi in enumerate(y):
        if F(yi)>0: return None
    acc=[F(0)]*len(c)
    for i,yi in enumerate(y):
        yi=F(yi)
        if yi==0: continue
        for k,v in rows[i][0].items(): acc[k]+=v*yi
    for j in range(len(c)):
        if acc[j]>c[j]: return None
    lb=F(model['const_exact'])+sum(F(rows[i][1])*F(y[i]) for i in range(len(rows)))
    return lb

if __name__=='__main__':
    q=8;n=3
    for p in profiles(n,q):
        for lam,mu,op in cell_list(q):
            m=build_model(q,n,p,lam,mu,op,use_scale=True)
            res=solve(m)
            val=m['const']+res.fun
            if val < -1.0: continue # only bad need tree
            y=res.ineqlin.marginals if hasattr(res,'ineqlin') else np.zeros(len(m['rows']))
            ok=False; lb=None
            for D in [10**4,10**6,10**9,10**12]:
                yy=[F(float(v)).limit_denominator(D) for v in y]
                lb=verify_dual(m,yy)
                if lb is not None and lb>F(-1): ok=True; break
            if not ok:
                print('FAIL',n,p,lam,mu,op,'val',val,'lb',lb)
                sys.exit()
    print('all n=3 nonbad rationalized ok')
