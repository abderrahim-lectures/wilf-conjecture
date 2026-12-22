#!/usr/bin/env python3
"""Generate exact rational LP dual certificates for q=9 base model, n range, 44 cells."""
import sys, os, json, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0,'scripts')
from q9model import build_model, all_profiles, cell_list

DENS = (10**3, 10**4, 10**5, 10**6, 10**7, 10**9, 10**12, 10**15)

def solve_float_dual(model):
    N=len(model['c']); const=float(model['const'])
    if N==0: return const, np.zeros(0)
    rows=model['rows']; M=len(rows)
    A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in model['c']])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None, None
    return const+res.fun, res.ineqlin.marginals

def exact_check(model,y):
    N=len(model['c']); acc=[F(0)]*N; dual=F(0)
    for i,yi in enumerate(y):
        if yi==0: continue
        if yi>0: return None
        d,ub=model['rows'][i]
        for k,v in d.items(): acc[k]+=yi*F(v)
        dual+=yi*F(ub)
    for k in range(N):
        if acc[k]>model['c'][k]: return None
    return model['const']+dual

def try_dual(model,marg):
    if marg is None: return None,None
    for den in DENS:
        y=[F(float(v)).limit_denominator(den) if abs(float(v))>1e-11 else F(0) for v in marg]
        lb=exact_check(model,y)
        if lb is not None and lb>F(-1):
            return y,lb
    return None,None

def work(args):
    p,cells=args; out=[]; bad=[]
    for lam,mu,op in cells:
        m=build_model(p,lam,mu,op,with_C=False)
        v,marg=solve_float_dual(m)
        if marg is None:
            bad.append(dict(n=m['n'],p=list(p),lam=str(lam),mu=str(mu),op=int(op),reason='lp_fail'))
            continue
        y,lb=try_dual(m,marg)
        if y is None:
            bad.append(dict(n=m['n'],p=list(p),lam=str(lam),mu=str(mu),op=int(op),reason='exact_fail',float_val=v))
        else:
            nz=[[i,yi.numerator,yi.denominator] for i,yi in enumerate(y) if yi!=0]
            out.append(dict(n=m['n'],p=list(p),lam=str(lam),mu=str(mu),op=int(op),
                            y=nz,lower_num=lb.numerator,lower_den=lb.denominator))
    return p,out,bad

def main():
    nlo=int(sys.argv[1]); nhi=int(sys.argv[2]); outfn=sys.argv[3]; badfn=sys.argv[4]; nw=int(sys.argv[5]) if len(sys.argv)>5 else 3
    cells=cell_list(); tasks=[]
    for n in range(nlo,nhi+1):
        for p in all_profiles(n): tasks.append((p,cells))
    t0=time.time(); nout=0
    with open(outfn,'w') as fout, open(badfn,'w') as fbad, Pool(nw) as pool:
        for i,(p,out,bad) in enumerate(pool.imap_unordered(work,tasks,chunksize=1)):
            for rec in out:
                fout.write(json.dumps(rec,separators=(',',':'))+'\n'); nout+=1
            fout.flush(); fbad.flush()
            for b in bad: fbad.write(json.dumps(b)+'\n')
            if (i+1)%50==0:
                print(f'{i+1}/{len(tasks)} profiles {nout} certs bad {sum(1 for _ in open(badfn))} elapsed {time.time()-t0:.1f}s',flush=True)
    print('DONE',len(tasks),'profiles',nout,'certs','time',time.time()-t0,flush=True)
if __name__=='__main__': main()
