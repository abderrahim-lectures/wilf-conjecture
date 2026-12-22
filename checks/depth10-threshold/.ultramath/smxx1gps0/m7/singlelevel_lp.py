#!/usr/bin/env python3
"""Self-contained exact model and dual verifier for the cell-free type-window
relaxation of the single-level profile p=(1,b,0^{q-3}) (q>=4,b>=1).

Variables x_{r,j} for 2<=r<=q-1 and max(r+1,2)<=j<=min(q,3r-1).
Objective const + sum c_j x_{r,j}, const=n(n-1)(q-1)-n*b, c_j=n(q-j)-q.
Rows: type capacity/degree cap  sum_j x_{r,j} <= B_r (one row per r;
we include both to match the general model, noting redundancy), and
condensed Macaulay bands r h_r^(w) <= (h1_w+r-1) h_{r-1}^(w),
w=1..q, r=2..q, h1_w=0 if w=1 else b.
"""
from fractions import Fraction as F
from math import comb

def build(q,b):
    n=b+1
    vars_=[]
    for r in range(2,q):
        hi=min(q,3*r-1)
        for j in range(r+1,hi+1):
            vars_.append((r,j))
    N=len(vars_)
    const=n*(n-1)*(q-1)-n*b
    c=[F(n*(q-j)-q) for (r,j) in vars_]
    rows=[]
    def add(d,ub):
        d={k:v for k,v in d.items() if v!=0}
        if d: rows.append((d,F(ub)))
    byr={}
    for idx,(r,j) in enumerate(vars_): byr.setdefault(r,[]).append(idx)
    for r in range(2,q):
        if r in byr:
            B=comb(b+r-1,r)
            add({i:1 for i in byr[r]},B)  # type capacity
            add({i:1 for i in byr[r]},B)  # degree cap (redundant but part of m4 model)
    def h1(w): return 0 if w<=1 else b
    for w in range(1,q+1):
        H1=h1(w)
        # H_r(w) = sum over vars with r fixed and r<=j<=min(q,r+w-1)
        for r in range(2,q+1):
            cur={idx:1 for idx,(rr,j) in enumerate(vars_) if rr==r and r<=j<=min(q,r+w-1)}
            if r==2:
                # 2 h_2 <= (H1+1) h_1 = (H1+1)*H1
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev={idx:1 for idx,(rr,j) in enumerate(vars_) if rr==r-1 and r-1<=j<=min(q,r-1+w-1)}
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    return dict(const=const,c=c,rows=rows,N=N,q=q,b=b,vars=vars_,n=n)

def solve_float(model):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    rows=model['rows']; N=model['N']; nr=len(rows)
    if N==0: return float(model['const']), []
    ri=[];ci=[];data=[];ub=np.zeros(nr)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): ri.append(i);ci.append(k);data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nr,N)).tocsc()
    c=np.array([float(x) for x in model['c']])
    res=linprog(c,A_ub=A,b_ub=ub,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None,None
    return float(model['const'])+res.fun, list(res.ineqlin.marginals)

def verify_dual(model,y):
    """y list (row_index, Fraction<=0). Returns exact dual lower bound."""
    N=model['N']; acc=[F(0)]*N; dobj=F(0); seen=set()
    for ri,yi in y:
        if ri in seen: raise AssertionError(('dup row',ri))
        seen.add(ri)
        yi=F(yi)
        if yi>0: raise AssertionError(('positive dual',ri,yi))
        d,ub=model['rows'][ri]; dobj+=yi*ub
        for k,a in d.items(): acc[k]+=yi*a
    for k in range(N):
        if acc[k]>model['c'][k]: raise AssertionError(('infeasible',k,acc[k],model['c'][k]))
    return model['const']+dobj

def exact_dual(model,marg):
    """Reconstruct a rational dual from float marginals; return list or None."""
    DENS=[10**4,10**6,10**8,10**10,10**12,10**15,10**18]
    for den in DENS:
        y=[]
        for i,v in enumerate(marg):
            if abs(v)<1e-12: continue
            if v>1e-9: return None
            yi=F(float(v)).limit_denominator(den)
            if yi>0: yi=F(0)
            if yi!=0: y.append((i,yi))
        try:
            lb=verify_dual(model,y)
            return y,lb
        except AssertionError:
            continue
    return None

def CT_cert(q,b):
    m=build(q,b); v,marg=solve_float(m)
    if marg is None: return None,None
    out=exact_dual(m,marg)
    if out is None: return v,None
    y,lb=out
    return v,(y,lb)

if __name__=='__main__':
    import sys
    for q in [10,11,12]:
        for b in range(1,9):
            v,res=CT_cert(q,b)
            print(q,b,'float',round(v,4) if v is not None else None,'exact',res[1] if res else None)
