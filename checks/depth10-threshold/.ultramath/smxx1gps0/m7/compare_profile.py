#!/usr/bin/env python3
"""Exact comparison of C_T(p), I_full(p), B_q(n), R_q(n), Phi_q(n) for
single-level profiles p=(1,b,0^{q-3})."""
from fractions import Fraction as F
from math import comb
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..','..','..','..','.ultramath','smxwy35aq','m4'))
# robust import by path
M4='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxwy35aq/m4'
sys.path.insert(0,M4)
from typewindow import model
from exact_dual_test import solve_float, try_dual, verify_dual

def Bq(n,q):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Rq(n,q):
    return min((q-k)*(n-comb(n+k-1,k)) for k in range(3,q+1))
def Phiq(n,q):
    return n*n-comb(n+q-2,q-1)

def I_full(q,p):
    n=sum(p); qm1=q-1
    P=[0]*(q+2)
    for w in range(1,q):
        P[w]=P[w-1]+p[w-1]
    # eta values
    etas=set([F(0),F(1)])
    for r in range(2,q+1):
        den=comb(n+r-2,r)
        for w in range(1,q+2-r):
            Pw=P[min(w,qm1)] if min(w,qm1)>=1 else 0
            etas.add(F(comb(Pw+r-2,r),den))
    pts=sorted(etas)
    def Bqk(k):
        return (q-k)*(n*n-comb(n+k-1,k))
    total=F(0)
    for i in range(len(pts)-1):
        if pts[i+1]==pts[i]: continue
        th=(pts[i]+pts[i+1])/2
        cap={}
        for r in range(2,q+1):
            # w_r minimal w in 1..q+1-r with eta>=th else q+2-r
            wr=q+2-r
            for w in range(1,q+2-r):
                Pw=P[min(w,qm1)]
                eta=F(comb(Pw+r-2,r),comb(n+r-2,r))
                if eta>=th:
                    wr=w; break
            cap[r]=q+2-r-wr
        # K = max k s.t. k-r+1<=cap[r] for all 2<=r<=k
        K=1
        for k in range(1,q+1):
            ok=True
            for r in range(2,k+1):
                if k-r+1>cap[r]: ok=False;break
            if ok: K=k
        val=min([Bqk(k) for k in range(1,K+1)]) if K>=1 else Bqk(1)
        total += (pts[i+1]-pts[i])*val
    return total

def cert_CT(p,q):
    m=model(p,q,cellfree=True)
    v,marg=solve_float(m)
    y,lb=try_dual(m,marg)
    return v,lb,(y is not None)

if __name__=='__main__':
    for q in [10,11,12]:
        print('=== q',q)
        for b in range(1,9):
            n=b+1
            p=[1]+[b]+[0]*(q-3)
            v,lb,ok=cert_CT(p,q)
            Lp=b
            ifl=I_full(q,p)
            print(f'b={b} n={n} Bq={Bq(n,q)} Rq={Rq(n,q)} Phi={Phiq(n,q)} CT={lb} I_full-nLp={ifl-n*Lp} witness_common_model=?')
