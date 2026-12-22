#!/usr/bin/env python3
"""LP over normalized Macaulay band variables lambda_{r,w} with profile caps
lambda_{r,w} <= C(P_w+r-2,r)/C(n+r-2,r), monotonicities, 0<=lambda<=1.
Objective lower bound on W0-rho. Float oracle only for exploration.
Returns min value and exact rational optimum if needed.
"""
import sys, os
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def cap_lambda_min(q,p, return_sol=False):
    n=sum(p)
    if n==1:
        return 0,None
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    # P_w for w=1..q-1
    P=[0]*(q+1); s=0
    for w in range(1,q):
        s+=p[w-1]
        P[w]=s
    vars=[]; idx={}
    for r in range(2,q+1):
        W=q+1-r
        for w in range(1,W+1):
            idx[(r,w)]=len(vars); vars.append((r,w))
    N=len(vars)
    c=np.zeros(N); ub=np.zeros(N)
    for k,(r,w) in enumerate(vars):
        Br=comb(n+r-2,r)
        coeff=(-q) if w==q+1-r else n
        c[k]=-coeff*Br  # minimize negative? linprog minimizes c*x = objective, we want min objective
        # Actually objective = const + sum coeff*Br*lambda; so c=coeff*Br directly
        c[k]=coeff*Br
        # cap
        if P[w]>=2:
            ub[k]=comb(P[w]+r-2,r)/Br
        else:
            ub[k]=0.0
    # Note objective const = n(n-1)(q-1)-nLp
    const=n*(n-1)*(q-1)-n*Lp
    A=[]; b=[]
    # monotone w: lam[r,w] <= lam[r,w+1]
    for r in range(2,q+1):
        W=q+1-r
        for w in range(1,W):
            row=np.zeros(N); row[idx[(r,w)]]=1; row[idx[(r,w+1)]]=-1
            A.append(row); b.append(0.0)
    # vertical: lam[r,w] <= lam[r-1,w] for r>=3 (w<=W_r)
    for r in range(3,q+1):
        W=q+1-r
        for w in range(1,W+1):
            row=np.zeros(N); row[idx[(r,w)]]=1; row[idx[(r-1,w)]]=-1
            A.append(row); b.append(0.0)
    bounds=[(0.0, float(ub[k])) for k in range(N)]
    res=linprog(c, A_ub=np.array(A) if A else None, b_ub=np.array(b) if b else None,
                bounds=bounds, method='highs')
    if not res.success:
        return None,None
    val=const + res.fun
    if return_sol:
        sol={vars[k]:res.x[k] for k in range(N)}
        return val,sol
    return val,None

def profiles_n(n,q):
    # p1..p_{q-1} sum n p1>=1 (including p_{q-1})
    parts=q-1
    def rec(i,rem):
        if i==parts: yield (rem,); return
        for v in range(rem+1):
            for t in rec(i+1,rem-v): yield (v,)+t
    for p1 in range(1,n+1):
        for rest in rec(1,n-p1): yield (p1,)+rest

if __name__=='__main__':
    tests=[(9,(1,0,0,2,0,0,0,0)), (10,(1,2,0,0,0,0,0,0)), (10,(3,1,0,0,0,0,0,0)),
           (10,(1,0,0,0,0,0,0,2)), (10,(1,0,8,0,0,0,0,0,0))]
    for q,p in tests:
        if len(p)!=q-1: p=p+tuple(0)*(q-1-len(p))
        val,sol=cap_lambda_min(q,p)
        print('q',q,'p',p,'n',sum(p),'val',val,'B',Bfun(q,sum(p)),'diff',val-Bfun(q,sum(p)))
