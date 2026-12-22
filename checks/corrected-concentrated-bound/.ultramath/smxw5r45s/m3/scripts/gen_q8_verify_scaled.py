#!/usr/bin/env python3
"""Generate and verify exact rational dual certificates for q=8 general profiles.

Model: q7-style type/level/band relaxation + scaling inequalities (SC, h=0).
For each profile p1+...+p6=n (p7=0), p1>=1, n=3..8, and each alpha-cell.
Outputs JSONL of exact rational duals; cases with numeric lower bound <= -1
(and not certifiable by a dual) are reported as BAD for separate branch trees.
"""
import sys, os, json, time, numpy as np
from fractions import Fraction as F
from math import comb
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lp_q8_general import build_model, solve, profiles, cell_list, Kfun, Bn

Q=8

def exact_verify(model, y):
    rows=[({k:F(v) for k,v in d.items()},F(ub)) for d,ub in model['rows']]
    c=[F(x) for x in model['c_exact']]
    if len(y)!=len(rows): return None
    for yi in y:
        if yi>0: return None
    acc=[F(0)]*len(c)
    for i,yi in enumerate(y):
        if yi==0: continue
        for k,v in rows[i][0].items(): acc[k]+=v*yi
    for j in range(len(c)):
        if acc[j]>c[j]: return None
    lb=F(model['const_exact'])+sum(rows[i][1]*y[i] for i in range(len(rows)) if y[i]!=0)
    return lb

def rationalize_verify(model, res):
    if not hasattr(res,'ineqlin') or res.ineqlin is None:
        y=[F(0)]*len(model['rows'])
        lb=exact_verify(model,y)
        return (y,lb) if lb is not None and lb>F(-1) else (None,None)
    yf=res.ineqlin.marginals
    # zero tiny entries
    yf=[0.0 if abs(v)<1e-11 else float(v) for v in yf]
    for D in [10**3,10**4,10**5,10**6,10**9,10**12]:
        y=[F(v).limit_denominator(D) if v!=0 else F(0) for v in yf]
        lb=exact_verify(model,y)
        if lb is not None and lb>F(-1):
            return y,lb
    return None,None

def process_profile(args):
    n,p=args
    p=tuple(p)
    out=[]; bad=[]
    for lam,mu,op in cell_list(Q):
        m=build_model(Q,n,p,lam,mu,op,use_scale=True)
        res=solve(m)
        if not res.success:
            bad.append({'n':n,'p':list(p),'lam':str(lam),'mu':str(mu),'op':op,'reason':'lp_fail','msg':res.message})
            continue
        val=m['const']+res.fun
        y,lb=rationalize_verify(m,res)
        if y is None:
            bad.append({'n':n,'p':list(p),'lam':str(lam),'mu':str(mu),'op':op,'reason':'rationalize_fail','float_val':val})
            continue
        # store sparse dual
        sparse=[]
        for i,yi in enumerate(y):
            if yi!=0:
                sparse.append([i,yi.numerator,yi.denominator])
        out.append({'n':n,'p':list(p),'lam':str(lam),'mu':str(mu),'op':int(op),
                    'lb':str(lb),'dual':sparse})
    return out,bad

def main():
    n=int(sys.argv[1])
    t0=time.time()
    profs=list(profiles(n,Q,pq_zero=True))
    import multiprocessing as mp
    allout=[]; allbad=[]
    with mp.Pool(4) as pool:
        for i,(out,bad) in enumerate(pool.imap_unordered(process_profile, [(n,p) for p in profs], chunksize=2)):
            allout.extend(out); allbad.extend(bad)
            if (i+1)%25==0:
                print(f'n={n} progress {i+1}/{len(profs)} certs={len(allout)} bad={len(allbad)} time={time.time()-t0:.1f}',flush=True)
    os.makedirs('certs',exist_ok=True)
    with open(f'certs/q8_scaled_n{n}.jsonl','w') as f:
        for row in allout: f.write(json.dumps(row)+'\n')
    with open(f'certs/q8_scaled_bad_n{n}.json','w') as f:
        json.dump(allbad,f,indent=1)
    lbs=[F(r['lb']) for r in allout]
    minlb=min(lbs) if lbs else None
    print(f'DONE n={n} profiles={len(profs)} certs={len(allout)} bad={len(allbad)} minlb={minlb} time={time.time()-t0:.1f}',flush=True)

if __name__=='__main__':
    main()
