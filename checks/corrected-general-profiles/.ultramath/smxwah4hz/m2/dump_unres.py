import sys,time
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model
from strong_rows import Strata, add_one_dec_all_rows, ffloor, fceil
import add_ineq9 as AI
from scipy.optimize import linprog
import numpy as np
from itertools import combinations_with_replacement
from sqrtree_test import NodeModel, separate_active, separate_all, check_tuple_Ck, check_tuple_S1
p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4]))
nm=NodeModel(p,lam,mu,op)
found=[]
def rec(active,fixed0,extra_rows,depth=0):
    if found: return
    ub={}
    for (u,r) in fixed0:
        for i in nm.bv.get((r,u),[]): ub[i]=0.0
    rows=list(nm.base_rows)+extra_rows
    for (u,r) in active:
        d={i:-1.0 for i in nm.bv.get((r,u),[])}
        if d: rows.append((d,-1.0))
    cuts_add=[]
    while True:
        val,x=nm.solve(rows,ub)
        if val is None: return
        if val>=-1+1e-7: return
        sep=separate_active(nm,x,active)
        if sep is not None:
            diff,d,rhs,meta=sep; rows.append(({i:F(v) for i,v in d.items()},rhs)); cuts_add.append((d,rhs)); continue
        un=set(nm.dec_strata)-set(active)-set(fixed0)
        if not un:
            found.append((active,fixed0,x,val)); return
        sepall=separate_all(nm,x)
        cand=None
        if sepall is not None:
            meta=sepall[3]
            if meta[0]=='S1':
                decs=[meta[1]] if not nm.sr.is_prim(meta[1]) else []
            else:
                decs=[s for s in meta[1] if not nm.sr.is_prim(s)]
            decs=[s for s in decs if s in un]
            if decs: cand=decs[0]
        if cand is None:
            pos=[(u,r) for (u,r) in un if any(x[i]>1e-7 for i in nm.bv.get((r,u),[]))]
            cand=(pos[0] if pos else sorted(un)[0])
        rec(active|{cand},fixed0,extra_rows+cuts_add,depth+1)
        rec(active,fixed0|{cand},extra_rows+cuts_add,depth+1)
        return
rec(set(),set(),[])
print('found unres',len(found))
if found:
    active,fixed0,x,val=found[0]
    print('val',val,'active',len(active),sorted(active),'fixed0',len(fixed0))
    print('positive vars:')
    beta={}
    for i,valx in enumerate(x):
        if valx>1e-7:
            ti,j=nm.m['vars'][i]; T=nm.m['types'][ti]; r=T[0]; cnt=dict(T[1]); n1=cnt.get(1,0);n2=cnt.get(2,0)
            print(f' i{i} x={valx:.4f} r{r} j{j} n1={n1} n2={n2} cap={T[2]}')
            beta[(r,j)]=beta.get((r,j),0)+valx
    print('beta', {k:round(v,4) for k,v in sorted(beta.items())})
    # test C_k over strata with positive beta
    strata=[(u,r,beta[(r,u)]) for (r,u) in sorted(beta) if beta[(r,u)]>1e-6]
    prim=[s for s in nm.prim_strata]
    allst=prim+[(u,r) for (r,u) in sorted(beta) if beta[(r,u)]>1e-6]
    print('test high k over positive strata, count',len(allst))
    for k in range(2,8):
        cnt=0; worst=None
        for combi in combinations_with_replacement(allst,k):
            if all(nm.sr.is_prim(s) for s in combi): continue
            r=check_tuple_Ck(nm.sr,x,combi,k)
            if r and r[0]>1e-6:
                cnt+=1
                if worst is None or r[0]>worst[0]: worst=r
        print(' k',k,'viol',cnt,'worst',worst[0] if worst else None, worst[3] if worst else None)
    # S1 all active
    worst=None
    for s0 in [(u,r) for (r,u) in sorted(beta) if beta[(r,u)]>1e-6]:
        for h in range(1,10):
            r=check_tuple_S1(nm.sr,x,s0,h)
            if r and r[0]>1e-6 and (worst is None or r[0]>worst[0]): worst=r
    print('S1 worst pos',worst[:3] if worst else None, worst[3] if worst else None)
