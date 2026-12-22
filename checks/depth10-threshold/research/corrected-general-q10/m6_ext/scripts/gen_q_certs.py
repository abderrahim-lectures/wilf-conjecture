#!/usr/bin/env python3
"""Generate exact rational dual certificates for p_{q-1}=0 base relaxation at general q.
Float LP oracle only; every stored dual verified exactly in Fraction arithmetic.
"""
import sys, os, json, gzip, time, argparse
from math import comb
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import model_all as M
from exact_basis import exact_basis_cert

DENS=(10**3,10**4,10**5,10**6,10**7,10**9,10**12)

def solve_float(model):
    N=model['N']; const=float(model['const'])
    if N==0: return const,[]
    rows=model['rows']; MM=len(rows)
    A=np.zeros((MM,N)); b=np.zeros(MM)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ub)
    c=np.array([float(x) for x in model['c']])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None,None
    return const+res.fun, res.ineqlin.marginals

def verify_dual(model,y_sparse,target):
    N=model['N']; MM=len(model['rows'])
    acc={}; dobj=F(0); seen=set()
    for ri,num,den in y_sparse:
        if ri in seen: raise AssertionError(('dup',ri))
        seen.add(ri); yi=F(num,den)
        if yi>0: raise AssertionError(('pos',ri,yi))
        d,ub=model['rows'][ri]; dobj+=yi*F(ub)
        for k,a in d.items(): acc[k]=acc.get(k,F(0))+yi*F(a)
    for k in range(N):
        if acc.get(k,F(0))>model['c'][k]: raise AssertionError(('infeas',k,acc.get(k,F(0)),model['c'][k]))
    lb=model['const']+dobj
    if lb<=target: raise AssertionError(('bound',lb,target))
    return lb

def try_dual(model,marg,target):
    if marg is None: return None,None
    for den in DENS:
        y=[F(float(v)).limit_denominator(den) if abs(v)>1e-11 else F(0) for v in marg]
        yp=[[i,yi.numerator,yi.denominator] for i,yi in enumerate(y) if yi!=0]
        try: lb=verify_dual(model,yp,target)
        except AssertionError: continue
        return yp,lb
    return None,None

def profiles_p0(n,q):
    # p_1+...+p_{q-2}=n, p_1>=1; return tuple length q-1 ending 0
    parts=q-2
    def rec(level,rem):
        if level==q-2:
            yield (rem,); return
        for v in range(rem+1):
            for tail in rec(level+1,rem-v): yield (v,)+tail
    for p1 in range(1,n+1):
        for rest in rec(2,n-p1): yield (p1,)+rest+(0,)

def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Phifun(q,n): return n*n-comb(n+q-2,q-1)

def work_profile(args):
    q,n,p,cells,skip_conc=args
    if skip_conc and all(x==0 for x in p[1:-1]):
        return (q,n,p,[],[],{'conc':True})
    shift=Phifun(q,n)-Bfun(q,n)
    out=[]; bad=[]
    for lam,mu,op in cells:
        model=M.build_all(p,lam,mu,op,q)
        target=F(-1)-shift
        v,marg=solve_float(model)
        y=None; lb=None
        if marg is not None:
            y,lb=try_dual(model,marg,target)
        if y is None:
            try: y,lb=exact_basis_cert(model,verify_dual,target)
            except Exception as e:
                bad.append(dict(n=n,p=list(p),lam=str(lam),mu=str(mu),op=int(op),err=str(e)))
                continue
        out.append(dict(n=n,p=list(p),lam=str(lam),mu=str(mu),op=int(op),y=y,lb=[lb.numerator,lb.denominator]))
    return (q,n,p,out,bad,{})

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('q',type=int); ap.add_argument('nlo',type=int); ap.add_argument('nhi',type=int)
    ap.add_argument('--out',required=True); ap.add_argument('--procs',type=int,default=4)
    ap.add_argument('--bad',default=None); ap.add_argument('--include-conc',action='store_true')
    a=ap.parse_args()
    cells=M.cell_list(a.q)
    tasks=[]
    for n in range(a.nlo,a.nhi+1):
        for p in profiles_p0(n,a.q):
            tasks.append((a.q,n,p,cells,not a.include_conc))
    t0=time.time(); ncert=0; allbad=[]; nprof=0
    with gzip.open(a.out,'wt') as fout, Pool(a.procs) as pool:
        for q,n,p,out,bad,stats in pool.imap_unordered(work_profile,tasks,chunksize=1):
            nprof+=1
            for rec in out:
                fout.write(json.dumps(rec,separators=(',',':'))+'\n'); ncert+=1
            allbad.extend(bad)
            if bad: print('BAD',bad[:2],flush=True)
            if nprof%20==0 or nprof==len(tasks):
                print(f'q={a.q} n={a.nlo}..{a.nhi} profiles {nprof}/{len(tasks)} certs {ncert} bad {len(allbad)} elapsed {time.time()-t0:.1f}s',flush=True)
    print('DONE q',a.q,'n',a.nlo,a.nhi,'profiles',nprof,'certs',ncert,'bad',len(allbad),'time %.1f'%(time.time()-t0),flush=True)
    if a.bad: json.dump(allbad,open(a.bad,'w'))
if __name__=='__main__': main()
