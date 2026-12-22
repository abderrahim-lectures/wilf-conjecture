import sys, time, json
import numpy as np
from fractions import Fraction as F
from q9base import build_model
from mylib import ineq_rows
from bb_test2 import solve_box

def ztree(m, rows, maxnodes=200000, target=-1.0):
    N=m['N']; TOT=len(m['c'])
    stack=[({}, {})]
    nodes=0; leaves=0; minleaf=None; nfrac=0
    while stack:
        lbd, ubd = stack.pop()
        nodes+=1
        val, x = solve_box(m, rows, lbd, ubd)
        if val is None:
            leaves+=1; continue
        # check fractional z
        cand=None; bs=0.0
        for i in range(N, TOT):
            l=lbd.get(i,0.0); u=ubd.get(i,1.0)
            if u-l<1e-9: continue
            v=x[i]; fr=min(v-l,u-v)
            if fr>1e-6 and fr>bs: bs=fr; cand=i
        if cand is None or val > target + 1e-7:
            leaves+=1
            if minleaf is None or val<minleaf: minleaf=val
            if cand is None and val<=target+1e-7: nfrac+=1
            continue
        i=cand
        stack.append((lbd, {**ubd, i:0}))
        stack.append(({**lbd, i:1}, ubd))
        if nodes>maxnodes: return ('MAX',nodes,leaves,minleaf,nfrac)
    return ('OK',nodes,leaves,minleaf,nfrac)

cases=[((2,1,0,0,0,0,0),'0','1/8',1),
       ((3,1,0,0,0,0,0),'0','1/8',1),
       ((5,1,0,0,0,0,0),'0','1/8',1),
       ((3,2,0,0,0,0,0),'0','1/8',1)]
for p,ls,ms,op in cases:
    lam=F(ls); mu=F(ms)
    m=build_model(p,lam,mu,bool(op),with_C=True)
    rows=list(m['rows'])+ineq_rows(m)
    t0=time.time(); r=ztree(m,rows,maxnodes=3000); print(p,ls,ms,op,r,'%.1f'%(time.time()-t0),flush=True)
