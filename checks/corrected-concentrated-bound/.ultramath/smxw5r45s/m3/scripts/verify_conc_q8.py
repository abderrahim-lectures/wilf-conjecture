#!/usr/bin/env python3
"""Exact rational dual certificates for concentrated q=8 strong bound using
band/Macaulay + scaling inequality beta_{5,3}+T_6 <= B_6."""
import numpy as np
from scipy.optimize import linprog
from math import comb
from fractions import Fraction as F
import json, sys

Q=8
def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def vars_list(q):
    return [(j,r) for r in range(2,q+1) for j in range(r,min(q,2*r-1)+1)]

def build(q,n,scale_mode='S1'):
    vs=vars_list(q); idx={v:i for i,v in enumerate(vs)}; N=len(vs)
    c=[F(n*(q-j)-q) for (j,r) in vs]
    rows=[]  # (label, dict idx->int coeff, ub Fraction)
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
    if scale_mode!='none':
        for r in range(2,q+1):
            for u in range(r,min(q,2*r-1)+1):
                if (u,r) not in idx: continue
                for k in range(2,q//r+1):
                    if k*(u-1)+1>q:
                        lab=('S',k,u,r)
                        if scale_mode=='S1' and lab!=('S',2,5,3):
                            continue
                        d={idx[(u,r)]:1}
                        for j in range(k*r,min(q,2*k*r-1)+1):
                            if (j,k*r) in idx: d[idx[(j,k*r)]]=d.get(idx[(j,k*r)],0)+1
                        rows.append((lab,d,F(B(n,k*r))))
    return vs,idx,c,rows

def solve_num(q,n,scale_mode='S1'):
    vs,idx,c,rows=build(q,n,scale_mode)
    A=np.zeros((len(rows),len(vs))); b=np.zeros(len(rows))
    for i,(lab,d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=v
        b[i]=float(ub)
    res=linprog(np.array([float(x) for x in c]),A_ub=A,b_ub=b,bounds=[(0,None)]*len(vs),method='highs')
    return res, vs, rows, c

if __name__=='__main__':
    for mode in ['S1','all','none']:
        print('=== scale mode',mode)
        for n in range(3,9):
            res,vs,rows,c=solve_num(Q,n,mode)
            S=K(Q,n)+res.fun
            print('n',n,'Smin',S)
            if mode=='S1' and n==3:
                y=res.ineqlin.marginals
                for i,(lab,d,ub) in enumerate(rows):
                    if abs(y[i])>1e-9:
                        print('  ',lab,'y=',y[i],'ub=',ub)
