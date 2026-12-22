#!/usr/bin/env python3
"""Float LP scan for general q, all profiles n in [nlo,nhi], p_{q-1}=0, cells, no C."""
import sys, time, json
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0, 'scripts')
from qmodel import build_model, all_profiles, cell_list

def solve_float(model):
    c=np.array([float(x) for x in model['c']]); N=len(c); const=float(model['const'])
    if N==0: return const
    rows=model['rows']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None
    return const+res.fun

def work(args):
    p,cells,q=args
    out=[]; mn=None
    for lam,mu,op in cells:
        m=build_model(p,lam,mu,op,with_C=False,q=q)
        v=solve_float(m)
        rec=(v,p,str(lam),str(mu),op,m['N'])
        if mn is None or (v is not None and v<mn[0]): mn=rec
        if v is not None and v+1<=1e-7: out.append(rec)
    return mn,out

def main():
    q=int(sys.argv[1]); nlo=int(sys.argv[2]); nhi=int(sys.argv[3])
    cells=cell_list(q)
    tasks=[(p,cells,q) for n in range(nlo,nhi+1) for p in all_profiles(n,q)]
    t0=time.time(); mins=[]; bad=[]
    with Pool(4) as pool:
        for i,(mn,out) in enumerate(pool.imap_unordered(work,tasks,chunksize=1)):
            mins.append(mn); bad.extend(out)
            if (i+1)%100==0: print(f'{i+1}/{len(tasks)} elapsed {time.time()-t0:.1f}s bad {len(bad)}',flush=True)
    print(f'DONE q={q} n={nlo}..{nhi} profiles={len(tasks)} cells={len(cells)} cases={len(tasks)*len(cells)} bad={len(bad)} time={time.time()-t0:.1f}')
    bad.sort(key=lambda r: r[0] if r[0] is not None else 1e9)
    print('BAD:')
    for r in bad[:100]: print(r)
    mins=[m for m in mins if m[0] is not None]
    mins.sort(key=lambda r:r[0])
    print('MIN per profile:')
    for r in mins[:15]: print(r)

if __name__=='__main__':
    main()
