#!/usr/bin/env python3
"""Exact rational dual certificates for the support-window cap LP.

For fixed (q,n,J) the LP maximizes
  F_q(n;lambda) = q*sum_{r=2}^q B_r(lambda_{r,W_r}-lambda_{r,W_r-1})
                  -(n-1)*(n+sum_{r=2}^{q-1} B_r lambda_{r,W_r-1})
                  - C(n+q-3,q-1)
over 0<=lambda_{r,w}<=1, lambda_{r,w}<=lambda_{r,w+1},
lambda_{r,w}<=lambda_{r-1,w}, and the iterated-Macaulay caps
  lambda_{r,w} <= C(P_w-1+r-1,r)/B_r
with P_w = n-1 for w<J and P_w = n for w>=J.
Here W_r=q+1-r, B_r=C(n+r-2,r).

A dual certificate is mu>=0 (one multiplier per inequality row A x <= b)
such that A^T mu >= c; then max F <= const + b.mu.  We store mu exactly
as rationals and verify with Fractions.  Float scipy/HiGHS is used only as
an oracle to propose mu.
"""
import os, sys, json, time
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.dirname(HERE)

def Br(n,r): return comb(n+r-2,r)
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Slack(q,n): return (Phi(q,n)-Bfun(q,n))-(Phi(q-1,n)-Bfun(q-1,n))

def build_model(q,n,J):
    """Return idx, c (ints), const (int), rows (list of (dict var->int coeff, Fraction rhs))."""
    Pfun=lambda w: n-1 if w<J else n
    idx={}
    for r in range(2,q+1):
        for w in range(1,q+2-r):
            idx[(r,w)]=len(idx)
    N=len(idx)
    c=[0]*N
    const=-(n-1)*n-comb(n+q-3,q-1)
    for r in range(2,q+1):
        Wr=q+1-r
        c[idx[(r,Wr)]] += q*Br(n,r)
        if Wr-1>=1:
            c[idx[(r,Wr-1)]] -= q*Br(n,r)
            if r<=q-1:
                c[idx[(r,Wr-1)]] -= (n-1)*Br(n,r)
    rows=[]
    for (r,w),i in idx.items():
        # upper bound lambda<=1
        rows.append(({i:1}, F(1)))
        # monotonicity in w
        if (r,w+1) in idx:
            rows.append(({i:1, idx[(r,w+1)]:-1}, F(0)))
        # monotonicity in r
        if (r-1,w) in idx:
            rows.append(({i:1, idx[(r-1,w)]:-1}, F(0)))
        h1=Pfun(w)-1
        cap=F(0) if h1<=0 else F(comb(h1+r-1,r), Br(n,r))
        if cap<1:
            rows.append(({i:1}, cap))
    return idx, c, const, rows

def solve_dual(q,n,J):
    idx,c,const,rows=build_model(q,n,J)
    N=len(idx); M=len(rows)
    A=lil_matrix((M,N))
    b=np.zeros(M)
    for ii,(d,ub) in enumerate(rows):
        b[ii]=float(ub)
        for k,v in d.items(): A[ii,k]=float(v)
    A=A.tocsr()
    cf=np.array(c,dtype=float)
    res=linprog(b, A_ub=-A.T.tocsr(), b_ub=-cf, bounds=[(0,None)]*M, method='highs')
    if not res.success:
        return None
    mu=res.x
    # rationalize with increasing denominators
    for D in (10**2,10**3,10**4,10**5,10**6,10**8,10**10,10**12,10**15,10**18):
        muf=[]
        for i,v in enumerate(mu):
            if abs(v)<1e-12: continue
            fv=F(float(v)).limit_denominator(D)
            if fv<0: fv=F(0)
            if fv!=0: muf.append((i,fv))
        # exact check
        acc=[F(0)]*N
        for i,fv in muf:
            d,ub=rows[i]
            for k,a in d.items():
                acc[k]+=fv*a
        if any(acc[k]<c[k] for k in range(N)):
            continue
        bound=F(const)+sum(fv*rows[i][1] for i,fv in muf)
        if bound<=Slack(q,n):
            return muf, bound, const, rows, c, N
    return None

def main():
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument('--qlo',type=int,default=17)
    ap.add_argument('--qhi',type=int,default=26)
    ap.add_argument('--out',default=os.path.join(ROOT,'certs','cap_certs.jsonl'))
    a=ap.parse_args()
    t0=time.time()
    table={}
    os.makedirs(os.path.dirname(a.out),exist_ok=True)
    with open(a.out,'w') as fout:
        for q in range(a.qlo,a.qhi+1):
            table[str(q)]={}
            for n in range(3,q-1):  # 3 <= n <= q-2; boundary handled separately
                sl=Slack(q,n)
                found=None
                for J in range(2,q):
                    r=solve_dual(q,n,J)
                    if r is not None:
                        found=(J,r); break
                if found is None:
                    print('NO J WORKS q=%d n=%d'%(q,n),flush=True)
                    table[str(q)][str(n)]={'Jmin':None,'slack':sl}
                    continue
                J,(muf,bound,const,rows,c,N)=found
                rec=dict(q=q,n=n,J=J,slack=sl,
                         mu=[[i,int(fv.numerator),int(fv.denominator)] for i,fv in muf],
                         bound=[int(bound.numerator),int(bound.denominator)])
                fout.write(json.dumps(rec,separators=(',',':'))+'\n')
                table[str(q)][str(n)]={'Jmin':J,'slack':sl,'bound':str(bound)}
                print('q=%2d n=%2d Jmin=%2d bound=%s slack=%d  (%.1fs)'%(q,n,J,bound,sl,time.time()-t0),flush=True)
    with open(os.path.join(ROOT,'out','cap_table.json'),'w') as f:
        json.dump(table,f,indent=1)
    print('DONE cap certs. elapsed %.1fs'%(time.time()-t0))

if __name__=='__main__':
    main()
