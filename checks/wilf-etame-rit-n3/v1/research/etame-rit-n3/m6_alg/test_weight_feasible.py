import sys,collections
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import has_injection

def border_constraints(X,a,m):
    Xs=set(X)
    out=[]
    for u in X:
        for i in range(3):
            b=list(u); b[i]+=1; b=tuple(b)
            if b in Xs: continue
            # border if all immediate preds in X (minimal outside)
            ok=True
            for k in range(3):
                if b[k]>0:
                    p=list(b); p[k]-=1; p=tuple(p)
                    if p not in Xs: ok=False; break
            if not ok: continue
            rb=sum(a[t]*b[t] for t in range(3))%m
            # find x in X with residue rb
            x=None
            for w in X:
                if sum(a[t]*w[t] for t in range(3))%m==rb:
                    x=w; break
            assert x is not None and x!=b
            v=tuple(b[t]-x[t] for t in range(3))
            out.append(v)
    return out

def feasible(constraints):
    # maximize t s.t. sum w=1, w_i >= t, v.w >= t
    # variables w1,w2,w3,t
    rows=[]; rhs=[]
    A=[]; b=[]
    # w_i - t >=0 -> -w_i + t <=0
    for i in range(3):
        row=[0.0]*4; row[i]=-1; row[3]=1; A.append(row); b.append(0.0)
    for v in constraints:
        row=[-float(v[0]),-float(v[1]),-float(v[2]),1.0]; A.append(row); b.append(0.0)
    # sum w =1
    Aeq=[[1.0,1.0,1.0,0.0]]; beq=[1.0]
    c=[0,0,0,-1.0]
    bounds=[(0,None)]*4
    res=linprog(c,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=bounds,method='highs')
    if not res.success: return None
    t=-res.fun
    if t<=1e-9: return False
    # rational verify vector w from res; use Fraction limit
    w=[Fraction(res.x[i]).limit_denominator(10**6) for i in range(3)]
    if sum(w)!=1: return None
    if not all(wi>0 for wi in w): return None
    if not all(sum(w[i]*v[i] for i in range(3))>0 for v in constraints): return None
    return True

if __name__=='__main__':
    ds=all_divsets(3,3)
    cnt=collections.Counter(); infeas=[]; tested=0
    for X in ds:
        if sum(1 for u in X if sum(u)==1)!=3: continue
        m=len(X)
        # find a slope by brute? has_injection doesn't return; find ourselves for m small
        sol=None
        import itertools
        for a in itertools.product(range(m),repeat=3):
            seen=set(); ok=True
            for u in X:
                r=sum(a[t]*u[t] for t in range(3))%m
                if r in seen: ok=False;break
                seen.add(r)
            if ok: sol=a; break
        if sol is None: continue
        tested+=1
        cons=border_constraints(X,sol,m)
        f=feasible(cons)
        cnt[f]+=1
        if f is not True: infeas.append((m,X,sol,cons,f))
    print('tested injective e3 D<=3',tested,'feasible',cnt[True],'infeasible/None',cnt[False],cnt[None])
    for x in infeas[:10]: print('BAD',x[0],x[1],x[2],x[4])
