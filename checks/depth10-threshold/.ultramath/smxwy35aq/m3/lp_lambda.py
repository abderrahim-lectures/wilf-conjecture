#!/usr/bin/env python3
"""Lambda-band LP: maximize Boolean truncation defect F_q(n;lambda)
subject to staircase monotonicity and (strengthened) Macaulay inequalities.
Float used only as discovery oracle."""
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def build_lp(q,p):
    n=sum(p)
    # p indexed 1..q-1 (tuple len q-1), p[q-1]=0
    P={}
    def Pw(w): return sum(p[j-1] for j in range(1,min(w,q-1)+1))
    vars_=[]
    idx={}
    for r in range(2,q+1):
        W=q+1-r
        for w in range(1,W+1):
            idx[(r,w)]=len(vars_); vars_.append((r,w))
    N=len(vars_)
    def lam(r,w):
        if w<=0: return None
        return idx[(r,w)]
    rows=[]; ub=[]
    def addrow(d,u):
        dd={i:F(v) for i,v in d.items() if v!=0}
        rows.append((dd,F(u)))
    # upper bound lambda<=1, lower >=0 via bounds
    # horizontal monotonicity lambda_{r,w} <= lambda_{r,w+1}
    for r in range(2,q+1):
        W=q+1-r
        for w in range(1,W):
            addrow({idx[(r,w)]:1, idx[(r,w+1)]:-1},0)
    # vertical lambda_{r,w} <= lambda_{r-1,w}
    for r in range(3,q+1):
        W=q+1-r
        for w in range(1,W+1):
            addrow({idx[(r,w)]:1, idx[(r-1,w)]:-1},0)
    # Macaulay
    for w in range(1,q):
        H1=Pw(w)-1
        # r=2: 2*B2*lam <= (H1+1)*H1, B2=n(n-1)/2 -> n(n-1) lam <= H1(H1+1)
        if (2,w) in idx:
            addrow({idx[(2,w)]:F(n*(n-1))}, F(H1*(H1+1)))
        for r in range(3,q+1):
            W=q+1-r
            if w<=W:
                # r B_r lam_{r,w} <= (H1+r-1) B_{r-1} lam_{r-1,w}
                Br=comb(n+r-2,r); Brm=comb(n+r-3,r-1)
                addrow({idx[(r,w)]:F(r*Br), idx[(r-1,w)]:F(-(H1+r-1)*Brm)},0)
    # objective: maximize F = q*alpha_q - (n-1)*C - C(n+q-3,q-1)
    # alpha_q=sum_{r=2}^q B_r (lam_{r,W_r}-lam_{r,W_r-1})
    # C=n+sum_{r=2}^{q-1} B_r lam_{r,W_r-1}
    c=np.zeros(N)
    for r in range(2,q+1):
        Br=comb(n+r-2,r)
        W=q+1-r
        # +q*Br*lam_{r,W} if W>=1 (r<=q)
        c[idx[(r,W)]] += q*Br
        # -q*Br*lam_{r,W-1} if W-1>=1
        if W-1>=1:
            c[idx[(r,W-1)]] += -q*Br
            if r<=q-1:
                c[idx[(r,W-1)]] += -(n-1)*Br
        elif r<=q-1:
            # W=1 => W-1=0, lambda_{r,0}=0 convention, so no C term? Wait C has lambda_{r,W_r-1}=lambda_{r,0}=0
            pass
    const=-(n-1)*n - comb(n+q-3,q-1)
    # scipy linprog minimizes c^T x; we maximize so minimize -c
    A=np.zeros((len(rows),N)); b=np.zeros(len(rows))
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(u)
    res=linprog(-c,A_ub=A,b_ub=b,bounds=[(0,1)]*N,method='highs')
    if not res.success:
        return None
    val=float(const) - res.fun  # const + c^T x = const - (-c)^T x
    return val, res.x, vars_, rows, c, const

if __name__=='__main__':
    q=11
    # test some profiles p_1..p_10 (p_10=0)
    tests=[]
    tests.append(('conc', [11]+[0]*9))
    tests.append(('p2=all', [1]+[10]+[0]*8))
    tests.append(('p1=1,p9=10?', [1]+[0]*7+[10,0]))
    tests.append(('p1=1,p2=1,p3=9', [1,1,9]+[0]*7))
    for name,p in tests:
        p=p+[0]*(q-1-len(p))
        out=build_lp(q,p)
        print(name,p[:q-1],'maxF=',None if out is None else out[0])
