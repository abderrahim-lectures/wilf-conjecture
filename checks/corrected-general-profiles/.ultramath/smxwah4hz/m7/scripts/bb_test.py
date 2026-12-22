import sys, time
sys.path.insert(0,'scripts')
from safe_model import build_safe
from q9model import build_model
import add_ineq9 as AI, add_strong as AS
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def make(p,lam,mu,op):
    m0=build_model(p,lam,mu,op,with_C=False)
    extra=AI.add_sameC_rows(m0)+AI.add_fixedC_rows(m0)+AI.add_SC_rows(m0)+AS.add_strong_rows(m0)
    m=build_safe(p,lam,mu,op)
    # dedupe rows
    best={}
    for d,ub in m['rows']+extra:
        key=tuple(sorted(d.items()))
        if key not in best or ub<best[key]: best[key]=ub
    rows=[(dict(k),v) for k,v in best.items()]
    # handle fixed vars in rows? rows include z; extras x only
    m['rows']=rows
    m['c']=list(m['c'])
    return m

def solve_lp(m,lb,ub):
    N=len(m['c']); rows=m['rows']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(u)
    bounds=[]
    for i in range(N): bounds.append((lb.get(i,0.0),ub.get(i,None)))
    res=linprog([float(x) for x in m['c']],A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(m['const'])+res.fun,res.x

def bb(m,maxnodes=2000,verbose=False):
    N=m['N']; P=m['P']; TOT=N+P
    caps=[float(m['types'][ti][2]) for ti,j in m['vars']]
    stack=[({}, {})]; nodes=0; leaves=0; maxd=0
    while stack:
        lbd,ubd=stack.pop(); nodes+=1; maxd=max(maxd,len(lbd)+len(ubd))
        val,x=solve_lp(m,lbd,ubd)
        if val is None or val>-1+1e-7:
            leaves+=1; continue
        # choose z fractional first, then x
        cand=None; bestscore=0; kind=None
        for z in range(P):
            i=N+z; l=lbd.get(i,0.0); u=ubd.get(i,1.0)
            if u-l<0.5: continue
            v=x[i]; sc=min(v-l,u-v)
            if sc>1e-6 and sc>bestscore: bestscore=sc; cand=i; kind='z'
        if cand is None:
            for i in range(N):
                l=lbd.get(i,0.0); u=ubd.get(i,caps[i])
                if u-l<0.5: continue
                v=x[i]; sc=min(v-l,u-v)
                if sc>1e-6 and sc>bestscore: bestscore=sc; cand=i; kind='x'
        if cand is None:
            # all integral
            leaves+=1; continue
        if kind=='z':
            stack.append((lbd,{**ubd,cand:0.0})); stack.append(({**lbd,cand:1.0},ubd))
        else:
            v=x[cand]; fl=float(np.floor(v)); ce=fl+1.0
            stack.append((lbd,{**ubd,cand:fl})); stack.append(({**lbd,cand:ce},ubd))
        if nodes>=maxnodes: return ('MAX',nodes,leaves,val)
    return ('OK',nodes,leaves,None)

if __name__=='__main__':
    import json
    cases=[((2,1,0,0,0,0,0),F(0),F(1,8),True),((2,1,0,0,0,0,0),F(1,8),F(1,8),False),((3,1,0,0,0,0,0),F(0),F(1,8),True)]
    for p,lam,mu,op in cases:
        t0=time.time(); m=make(p,lam,mu,op)
        print('case',p,lam,mu,op,'rows',len(m['rows']),'N',m['N'],'P',m['P'])
        r=bb(m,maxnodes=300)
        print('  result',r,'time',time.time()-t0)
