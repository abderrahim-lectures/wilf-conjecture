#!/usr/bin/env python3
"""Float LP scan of q=8 all profiles n=3..8 with same-stratum (C) linear inequalities."""
import sys, time, json, os
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/scripts')
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from multiprocessing import Pool
from math import comb
from q8model import all_profiles, cell_list, build_model, Q

def add_sameC_rows(model):
    """Append linear rows for unconditional same-stratum (C)."""
    rows=list(model['rows']); N=model['N']; n=model['n']; b=model['b']
    vars_=model['vars']; types=model['types']
    bv={}
    for i,(ti,jj) in enumerate(vars_):
        r=types[ti][0]
        bv.setdefault((r,jj),[]).append(i)
    # r>=2 strata
    for r in range(2,Q+1):
        t=2*r
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            d={}
            for i in bv[(r,u)]: d[i]=d.get(i,0)+2
            if t<=Q:
                for l in range(t,min(Q,2*u-2)+1):
                    for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
            if d: rows.append((d, F(comb(n+t-2,t)+1) if t<=Q else F(comb(n+t-2,t)+1)))
    # r=1 strata: |A_{u,1}|=b[u], target t=2
    B2=comb(n+2-2,2)
    for u in sorted(b):
        d={}
        for l in range(2,min(Q,2*u-2)+1):
            for i in bv.get((2,l),[]): d[i]=d.get(i,0)+1
        # 2 b_u + sum <= B_2+1
        if d or b[u]>0:
            rows.append((d, F(B2+1-2*b[u])))
    return rows

def solve_float(model):
    N=model['N']
    const=float(model['const'])
    if N==0:
        # check rows feasibility with no vars: ub must be >=0
        for d,ub in add_sameC_rows(model):
            if d=={} and ub<0: return None
        return const
    c=np.array([float(x) for x in model['c']]); 
    rows=add_sameC_rows(model)
    M=len(rows)
    A=np.zeros((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None
    return const+res.fun

def work(args):
    p,cells=args
    minv=None; bad=[]
    for (lam,mu,op) in cells:
        m=build_model(p,lam,mu,op,with_C=False)
        v=solve_float(m)
        rec=(v,p,str(lam),str(mu),op,m['N'])
        if minv is None or v<minv[0]: minv=rec
        if v is None or v+1<=1e-7: bad.append(rec)
    return minv,bad

def main():
    nlo=int(sys.argv[1]) if len(sys.argv)>1 else 3
    nhi=int(sys.argv[2]) if len(sys.argv)>2 else 8
    cells=cell_list()
    tasks=[]
    for n in range(nlo,nhi+1):
        for p in all_profiles(n):
            tasks.append((p,cells))
    t0=time.time(); allbad=[]; mins=[]
    with Pool(4) as pool:
        for i,(minv,bad) in enumerate(pool.imap_unordered(work,tasks,chunksize=4)):
            mins.append(minv); allbad.extend(bad)
            if (i+1)%300==0:
                print(f'{i+1}/{len(tasks)} elapsed {time.time()-t0:.1f}s bad {len(allbad)}',flush=True)
    print('DONE',len(tasks),'profiles elapsed',time.time()-t0,'bad',len(allbad))
    allbad.sort(); mins.sort()
    print('BAD (first 50):')
    for r in allbad[:50]: print(r)
    print('MIN (top 20):')
    for r in mins[:20]: print(r)

if __name__=='__main__': main()
