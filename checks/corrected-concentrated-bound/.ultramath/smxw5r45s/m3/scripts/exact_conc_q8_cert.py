#!/usr/bin/env python3
"""Exact rational dual verification of the concentrated q=8 strong bound.

Primal relaxation:
  variables beta_{j,r} >= 0 for 2<=r<=q, r<=j<=min(q,2r-1).
  objective S = K_8(n) + sum_{j,r} (n(8-j)-8) beta_{j,r}  (strong gap).
  constraints:
    (T_r) sum_j beta_{j,r} <= B(n,r)=C(n+r-2,r)
    (M_{r,w}) r h_r^(w) <= (n+r-2) h_{r-1}^(w)  (with h_1^(w)=n-1)
    (SC) beta_{5,3} + sum_j beta_{j,6} <= B(n,6).
Every concentrated numerical semigroup of depth 8 satisfies these constraints
(Lemma 1.2 + the scaling/multiplication inequality), and every beta is integral.
"""
from fractions import Fraction as F
from math import comb
import json, sys
import numpy as np
from scipy.optimize import linprog

Q=8
def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def vars_list(q):
    return [(j,r) for r in range(2,q+1) for j in range(r,min(q,2*r-1)+1)]

def build(q,n):
    vs=vars_list(q); idx={v:i for i,v in enumerate(vs)}; N=len(vs)
    c=[F(n*(q-j)-q) for (j,r) in vs]
    rows=[]
    for r in range(2,q+1):
        d={idx[(j,r)]:1 for j in range(r,min(q,2*r-1)+1)}
        rows.append((('T',r),d,F(B(n,r))))
    h1=n-1
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            d={}
            for j in range(r,min(q,r+w-1)+1):
                if (j,r) in idx: d[idx[(j,r)]]=d.get(idx[(j,r)],0)+r
            if r==2:
                if d: rows.append((('M',r,w),d,F((h1+1)*h1)))
            else:
                for j in range(r-1,min(q,r-1+w-1)+1):
                    if (j,r-1) in idx: d[idx[(j,r-1)]]=d.get(idx[(j,r-1)],0)-(h1+r-1)
                if d: rows.append((('M',r,w),d,F(0)))
    # single scaling inequality beta_{5,3}+T_6 <= B(n,6)
    d={idx[(5,3)]:1}
    for j in range(6,min(q,2*6-1)+1):
        if (j,6) in idx: d[idx[(j,6)]]=d.get(idx[(j,6)],0)+1
    rows.append((('SC',),d,F(B(n,6))))
    return vs,idx,c,rows

def verify_dual(n,y):
    vs,idx,c,rows=build(Q,n)
    assert len(y)==len(rows)
    # y <= 0
    for i,yi in enumerate(y):
        if yi>0: return None,('dual sign',i,yi)
    # A^T y <= c
    acc=[F(0)]*len(vs)
    for i,yi in enumerate(y):
        if yi==0: continue
        for k,v in rows[i][1].items(): acc[k]+=F(v)*yi
    for j in range(len(vs)):
        if acc[j]>c[j]: return None,('dual infeasible',vs[j],acc[j],c[j])
    dualobj=sum(F(rows[i][2])*y[i] for i in range(len(rows)))
    lb=F(K(Q,n))+dualobj
    return lb,(c,rows,vs)

def solve_numeric(n):
    vs,idx,c,rows=build(Q,n)
    A=np.zeros((len(rows),len(vs))); b=np.zeros(len(rows))
    for i,(lab,d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=v
        b[i]=float(ub)
    res=linprog(np.array([float(x) for x in c]),A_ub=A,b_ub=b,bounds=[(0,None)]*len(vs),method='highs')
    return res,vs,rows

def rationalize(n,res,rows):
    y=res.ineqlin.marginals
    # try increasing denominators until exact verification passes
    for D in [10**2,10**3,10**4,10**5,10**6,10**9,10**12]:
        yy=[F(float(val)).limit_denominator(D) for val in y]
        lb,info=verify_dual(n,yy)
        if lb is not None and lb>F(-1):
            return yy,lb
    # fallback: solve exact linear system on support using fractions? 
    return None,None

def main():
    allcerts={}
    for n in range(3,9):
        res,vs,rows=solve_numeric(n)
        assert res.success
        Smin=K(Q,n)+res.fun
        yy,lb=rationalize(n,res,rows)
        print('n',n,'numeric Smin',Smin,'exact dual lb',lb,'ok',lb is not None and lb>F(-1))
        if yy is None:
            print('  FAILED to rationalize')
            continue
        # store only nonzero y with row labels
        cert=[(rows[i][0],str(yy[i])) for i in range(len(rows)) if yy[i]!=0]
        allcerts[n]={'lb':str(lb),'dual':cert}
    json.dump({'q':Q,'certs':allcerts},open('conc_q8_certs.json','w'),indent=1)
    print('wrote conc_q8_certs.json')

if __name__=='__main__':
    main()
