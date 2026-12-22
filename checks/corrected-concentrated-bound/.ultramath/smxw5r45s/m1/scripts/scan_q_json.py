#!/usr/bin/env python3
import sys, time, json
import numpy as np
from scipy.optimize import linprog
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
    bad=[]; mn=None; cnt=0
    for lam,mu,op in cells:
        m=build_model(p,lam,mu,op,with_C=False,q=q)
        v=solve_float(m); cnt+=1
        if mn is None or (v is not None and v<mn[0]): mn=(v,p,str(lam),str(mu),op,m['N'])
        if v is not None and v+1<=1e-7:
            bad.append(dict(n=m['n'],p=list(p),lam=str(lam),mu=str(mu),op=int(op),float_val=v,N=m['N']))
    return mn,bad,cnt

def main():
    q=int(sys.argv[1]); nlo=int(sys.argv[2]); nhi=int(sys.argv[3]); outfn=sys.argv[4]
    cells=cell_list(q)
    tasks=[(p,cells,q) for n in range(nlo,nhi+1) for p in all_profiles(n,q)]
    t0=time.time(); allbad=[]; mins=[]; total=0
    with Pool(4) as pool:
        for i,(mn,bad,cnt) in enumerate(pool.imap_unordered(work,tasks,chunksize=1)):
            total+=cnt; allbad.extend(bad); mins.append(mn)
            if (i+1)%200==0: print(f'{i+1}/{len(tasks)} cases={total} bad={len(allbad)} elapsed={time.time()-t0:.1f}',flush=True)
    mins=[m for m in mins if m is not None]; mins.sort(key=lambda r:r[0])
    allbad.sort(key=lambda b:b['float_val'])
    json.dump(dict(q=q,nlo=nlo,nhi=nhi,cells=len(cells),profiles=len(tasks),cases=total,
                   bad=allbad,mins=mins[:50],time=time.time()-t0), open(outfn,'w'))
    print(f'DONE q={q} n={nlo}..{nhi} profiles={len(tasks)} cases={total} bad={len(allbad)} time={time.time()-t0:.1f}',flush=True)
if __name__=='__main__': main()
