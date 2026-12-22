#!/usr/bin/env python3
import sys, os
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0,'scripts')
import model_all as M
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Phifun(q,n): return n*n-comb(n+q-2,q-1)
def solve(model):
    N=model['N']; const=float(model['const'])
    if N==0: return const
    rows=model['rows']; A=np.zeros((len(rows),N)); bb=np.zeros(len(rows))
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    c=np.array([float(x) for x in model['c']])
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None
    return const+res.fun
def eval_profile(q,p):
    n=sum(p); shift=Phifun(q,n)-Bfun(q,n)
    vals=[]
    for lam,mu,op in M.cell_list(q):
        m=M.build_all(p,lam,mu,op,q)
        v=solve(m)
        vals.append((v+shift if v is not None else None,str(lam),str(mu),op))
    return sorted([v for v in vals if v[0] is not None])
if __name__=='__main__':
    q=int(sys.argv[1]); p=tuple(int(x) for x in sys.argv[2].split(','))
    print(eval_profile(q,p)[:5])
