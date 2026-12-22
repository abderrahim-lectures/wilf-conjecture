#!/usr/bin/env python3
"""Generate exact rational dual certificates for q=8 all profiles n=3..8.

Model: q7-style type/level/band relaxation (from m1's q8model) plus
unconditional linear inequalities:
  * same-stratum (C): 2 beta_{u,r} + sum_{j=2r}^{min(q,2u-2)} beta_{j,2r} <= B_{2r}+1
  * fixed-primitive (C): |V| + sum_{j=t}^{min(q,u+v-2)} beta_{j,t} <= B_t
  * scaling (SC): beta_{u,r}+T_{kr} <= B_{kr} (r>=2),
                  b_u + T_k <= B_k (r=1),
    for k(u-1)+1 > q.
All arithmetic exact (Fraction) in verification; float LP only discovers duals.
"""
import sys, os, json, gzip, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool
from q8model import build_model, all_profiles, cell_list
import add_ineq as AI

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def verify_dual_exact(m, rows, ypairs, target=F(-1)):
    acc=[F(0)]*m['N']; dualobj=F(0)
    for ri,ys in ypairs:
        y=F(ys)
        if y>0: return None,('y>0',ri)
        d,ub=rows[ri]
        dualobj+=y*F(ub)
        for k,v in d.items(): acc[k]+=F(v)*y
    for k in range(m['N']):
        if acc[k]>F(m['c'][k]): return None,('infeas',k,acc[k],m['c'][k])
    lb=F(m['const'])+dualobj
    if lb<=target: return lb,('weak',lb)
    return lb,None

def process_profile(args):
    n,p,cells=args
    out=[]; exc=[]; fails=[]
    for ci,(lam,mu,op) in enumerate(cells):
        m=build_model(p,lam,mu,op,with_C=False)
        N=m['N']
        rows=ext_rows(m)
        recmeta=(n,list(p),f"{lam.numerator}/{lam.denominator}",f"{mu.numerator}/{mu.denominator}",op)
        if N==0:
            ok=all(F(ub)>=0 for d,ub in rows if len(d)==0)
            lb=F(m['const'])
            if (not ok) or lb<=F(-1):
                exc.append(recmeta+(float(lb),))
            else:
                out.append(list(recmeta)+['lp',[],str(lb)])
            continue
        c=np.array([float(x) for x in m['c']])
        M=len(rows)
        A=np.zeros((M,N)); bb=np.zeros(M)
        for i,(d,ub) in enumerate(rows):
            for k,v in d.items(): A[i,k]=float(v)
            bb[i]=float(ub)
        res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
        if not res.success:
            fails.append((str(p),str(lam),str(mu),op,'LPfail',res.status)); continue
        lbf=float(m['const'])+res.fun
        if lbf <= -0.9:
            exc.append(recmeta+(lbf,))
            continue
        marg=res.ineqlin.marginals
        ypairs=[[i,str(F(float(marg[i])).limit_denominator(10**9))] for i in range(M) if marg[i]<-1e-11]
        lb,err=verify_dual_exact(m,rows,ypairs)
        if err:
            ok=False
            for den in [10**4,10**5,10**6,10**7,10**8]:
                yp2=[[i,str(F(float(marg[i])).limit_denominator(den))] for i in range(M) if marg[i]<-1e-11]
                lb2,err2=verify_dual_exact(m,rows,yp2)
                if not err2: lb=lb2; ypairs=yp2; ok=True; break
            if not ok:
                fails.append(recmeta+(lbf,str(err))); continue
        out.append(list(recmeta)+['lp',ypairs,str(lb)])
    return out,exc,fails

def main():
    cells=cell_list()
    tasks=[]
    for n in range(3,9):
        for p in all_profiles(n):
            tasks.append((n,p,cells))
    t0=time.time(); allout=[]; allexc=[]; allfails=[]
    with Pool(4) as pool:
        for i,(out,exc,fails) in enumerate(pool.imap_unordered(process_profile,tasks,chunksize=2)):
            allout.extend(out); allexc.extend(exc); allfails.extend(fails)
            if (i+1)%100==0:
                print(f"{i+1}/{len(tasks)} cases {len(allout)} exc {len(allexc)} fails {len(allfails)} elapsed {time.time()-t0:.1f}s",flush=True)
    print('DONE cases',len(allout),'exceptions',len(allexc),'fails',len(allfails),'elapsed',time.time()-t0)
    print('EXCEPTIONS:')
    for e in allexc: print(e)
    print('FAILS:')
    for e in allfails[:30]: print(e)
    data={'q':8,'cases':allout,'exceptions':allexc,'fails':allfails}
    with gzip.open('q8_all_linear_certs.json.gz','wt') as f:
        json.dump(data,f)
    print('saved q8_all_linear_certs.json.gz')

if __name__=='__main__': main()
