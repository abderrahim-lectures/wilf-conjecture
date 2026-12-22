from typewindow import *
from explore_task4 import profiles
from fractions import Fraction as F
import numpy as np, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

DENS=(10**3,10**4,10**5,10**6,10**7,10**8,10**9,10**10,10**12,10**15,10**18)

def solve_float(model):
    rows=model['rows']; N=model['N']; nr=len(rows)
    if N==0: return float(model['const']), []
    data=[];ri=[];ci=[];ub=np.zeros(nr)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items():
            ri.append(i);ci.append(k);data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nr,N)).tocsc()
    c=np.array([float(x) for x in model['c']])
    res=linprog(c,A_ub=A,b_ub=ub,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None,None
    marg=list(res.ineqlin.marginals)
    return float(model['const'])+res.fun, marg

def verify_dual(model, y_sparse, target=None):
    N=model['N']; acc={}; dobj=F(0); seen=set()
    for ri,num,den in y_sparse:
        if ri in seen: raise AssertionError(('dup',ri))
        seen.add(ri); yi=F(num,den)
        if yi>0: raise AssertionError(('pos',ri,yi))
        d,ub=model['rows'][ri]; dobj+=yi*F(ub)
        for k,a in d.items(): acc[k]=acc.get(k,F(0))+yi*F(a)
    for k in range(N):
        if acc.get(k,F(0))>model['c'][k]: raise AssertionError(('infeas',k,acc.get(k,F(0)),model['c'][k]))
    lb=model['const']+dobj
    if target is not None and lb<target: raise AssertionError(('bound',lb,target))
    return lb

def try_dual(model,marg,target=None):
    if marg is None: return None,None
    # clamp tiny positive to 0? marginals should be <=0
    for den in DENS:
        y=[]
        for i,v in enumerate(marg):
            if abs(v)<1e-12: yi=F(0)
            else: yi=F(float(v)).limit_denominator(den)
            if yi!=0: y.append([i,yi.numerator,yi.denominator])
        try:
            lb=verify_dual(model,y,target)
            return y,lb
        except AssertionError:
            continue
    return None,None

if __name__=='__main__':
    t0=time.time(); tot=0; fails=0; failed=[]
    for q in [10,11,12]:
        for n in [3,4]:
            for p in profiles(n,q):
                model_cf=None
                m=model(p,q,cellfree=True)
                v,marg=solve_float(m)
                tot+=1
                y,lb=try_dual(m,marg)
                if y is None or abs(float(lb)-v)>1e-6*max(1,abs(v)):
                    fails+=1; failed.append((q,p,v,lb))
                    if fails<10: print("FAIL",q,p,v,lb)
                # also check lb equals float opt
    print(f"tot={tot} fails={fails} time={time.time()-t0:.1f}s")
