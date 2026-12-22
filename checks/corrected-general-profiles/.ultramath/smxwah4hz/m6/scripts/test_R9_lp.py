#!/usr/bin/env python3
import sys,time
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
sys.path.insert(0,'../../../.ultramath/smxw5r45s/m2')
from q9model import build_model, all_profiles, cell_list
import add_ineq9 as AI

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def r9_obj(m):
    n=m['n']
    const=F((n-1)*n + comb(n+6,8))
    coeff=[]
    for (ti,j) in m['vars']:
        coeff.append(F((n-1) - (n+8) if j==9 else (n-1)))
    return const,coeff

def solve_case(args):
    p,lam,mu,op,use_ext=args
    m=build_model(p,lam,mu,op,with_C=False,q=9)
    rows=ext_rows(m) if use_ext else list(m['rows'])
    N=m['N']
    const,coeff=r9_obj(m)
    if N==0: return (float(const),str(const),p,str(lam),str(mu),op)
    c=np.array([float(x) for x in coeff]); M=len(rows)
    A=np.zeros((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    if not res.success: return (None,'LPFAIL',p,str(lam),str(mu),op)
    val=float(const)+res.fun
    return (val, str(const+sum(coeff[i]*F(res.x[i]).limit_denominator(10**9) for i in range(N))), p,str(lam),str(mu),op)

if __name__=='__main__':
    nlo=int(sys.argv[1]); nhi=int(sys.argv[2]); use_ext=int(sys.argv[3]) if len(sys.argv)>3 else 1
    cells=cell_list()
    tasks=[]
    for n in range(nlo,nhi+1):
        for p in all_profiles(n):
            for lam,mu,op in cells:
                tasks.append((p,lam,mu,op,bool(use_ext)))
    t0=time.time(); best=None; bad=[]
    with Pool(4) as pool:
        for i,res in enumerate(pool.imap_unordered(solve_case,tasks,chunksize=8)):
            val=res[0]
            if val is None or val<0:
                bad.append(res)
            if best is None or (val is not None and val<best[0]): best=res
            if (i+1)%500==0: print(f'{i+1}/{len(tasks)} bad {len(bad)} best {best[0] if best else None} t {time.time()-t0:.0f}s',flush=True)
    bad.sort(key=lambda r:(r[0] is None, r[0] if r[0] is not None else 0))
    print('DONE cases',len(tasks),'bad',len(bad),'time',time.time()-t0)
    print('BEST',best)
    for r in bad[:40]: print('BAD',r)
