#!/usr/bin/env python3
"""Float LP oracle probe for base band relaxation at general q.
Objective: lower bound on W0 - B_q(n) - c*L_p (or W0-Phi).
Uses scipy linprog only as oracle; exact checks separate.
"""
import sys, os, json, argparse
from math import comb
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
REPO=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..','..','..'))
sys.path.insert(0,os.path.join(REPO,'research/closest-key-lemmas'))
import qmodel_ref as qm

def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Phifun(q,n): return n*n-comb(n+q-2,q-1)

def solve_model(model):
    N=model['N']; const=float(model['const'])
    if N==0: return const, []
    rows=model['rows']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in model.get('cvec', model.get('c'))])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None,None
    return const+res.fun, res.ineqlin.marginals

def eval_profile(q,p,target='B',cLp=0, cells=None):
    n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,q-1))
    shift = (Phifun(q,n)-Bfun(q,n)) if target=='B' else 0
    vals=[]
    for (lam,mu,op) in (cells if cells is not None else qm.cell_list(q)):
        m=qm.build_model(p,lam,mu,op,q=q)
        v,marg=solve_model(m)
        if v is None: vals.append((None,lam,mu,op)); continue
        lb = v + float(shift) - cLp*Lp
        vals.append((lb,lam,mu,op))
    return vals

if __name__=='__main__':
    q=int(sys.argv[1]); p=tuple(int(x) for x in sys.argv[2].split(','))
    target=sys.argv[3] if len(sys.argv)>3 else 'B'
    cLp=float(sys.argv[4]) if len(sys.argv)>4 else 0.0
    vals=eval_profile(q,p,target,cLp)
    vals=[v for v in vals if v[0] is not None]
    mn=min(vals)
    print('q',q,'p',p,'n',sum(p),'target',target,'cLp',cLp,'Lp',sum((j-1)*p[j-1] for j in range(1,q-1)),'min lb',mn)
    print('worst 5:',sorted(vals)[:5])
