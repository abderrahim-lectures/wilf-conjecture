#!/usr/bin/env python3
"""Scan the support-window cap LP: max F_q(n;lambda) over
0<=lambda<=1, lambda monotone (w and r), lambda_{r,w} <= C(P_w-1+r-1,r)/B_r,
where P_w = n-1 for w<J and P_w = n for w>=J.
Returns maxF and Slack so we can find the minimal support cutoff J
such that maxF <= Slack."""
import sys
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def Br(n,r): return comb(n+r-2,r)
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Slack(q,n): return (Phi(q,n)-Bfun(q,n))-(Phi(q-1,n)-Bfun(q-1,n))

def capLP(q,n,Pfun):
    """max F over cap polytope; Pfun(w)-> bound on P_w."""
    idx={}
    for r in range(2,q+1):
        for w in range(1,q+2-r):
            idx[(r,w)]=len(idx)
    N=len(idx)
    c=np.zeros(N); const=-(n-1)*n-comb(n+q-3,q-1)
    for r in range(2,q+1):
        Wr=q+1-r
        c[idx[(r,Wr)]] += q*Br(n,r)
        if Wr-1>=1:
            c[idx[(r,Wr-1)]] -= q*Br(n,r)
            if r<=q-1: c[idx[(r,Wr-1)]] -= (n-1)*Br(n,r)
    rows=[]; b=[]
    for (r,w),i in idx.items():
        rows.append(([i],[1.0])); b.append(1.0)
        if (r,w+1) in idx:
            rows.append(([i,idx[(r,w+1)]],[1.0,-1.0])); b.append(0.0)
        if (r-1,w) in idx:
            rows.append(([i,idx[(r-1,w)]],[1.0,-1.0])); b.append(0.0)
        Pw=Pfun(w); h1=Pw-1
        cap=0.0 if h1<0 else comb(h1+r-1,r)/Br(n,r)
        if cap<1.0-1e-15:
            rows.append(([i],[1.0])); b.append(min(cap,1.0))
    A=lil_matrix((len(rows),N))
    for ii,(cols,vals) in enumerate(rows):
        for k,v in zip(cols,vals): A[ii,k]=v
    res=linprog(-c,A_ub=A.tocsr(),b_ub=np.array(b),bounds=[(0,1)]*N,method='highs')
    if not res.success: return None
    return -res.fun+const

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--qlo',type=int,default=17); ap.add_argument('--qhi',type=int,default=22)
    ap.add_argument('--nlo',type=int,default=3); ap.add_argument('--nhi',type=int,default=12)
    a=ap.parse_args()
    for q in range(a.qlo,a.qhi+1):
        for n in range(a.nlo,min(a.nhi,q)+1):
            sl=Slack(q,n)
            base=capLP(q,n,lambda w:n)
            Jmin=None; vals={}
            for J in range(2,q):
                v=capLP(q,n,lambda w,J=J: n-1 if w<J else n)
                vals[J]=v
                if v is not None and v<=sl:
                    Jmin=J; break
            # number of residual profiles supported in levels 1..Jmin-1: p1>=1, sum_{1}^{Jmin-1} p = n
            resid=None
            if Jmin:
                # compositions of n into Jmin-1 parts with p1>=1 = C(n-1 + Jmin-2, Jmin-2)
                resid=comb(n-1+Jmin-2, Jmin-2) if Jmin>=2 else 1
            print('q=%d n=%d Slack=%d base=%.1f Jmin=%s resid=%s'%(q,n,sl,base if base is not None else float('nan'),Jmin,resid), flush=True)
