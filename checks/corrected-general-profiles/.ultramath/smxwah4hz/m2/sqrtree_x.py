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
from sqrtree_test import NodeModel

def solve_node(nm,rows,lb,ub):
    N=nm.N
    if N==0: return float(nm.m['const']),None
    A=np.zeros((len(rows),N)); bb=np.zeros(len(rows))
    for ri,(d,ubv) in enumerate(rows):
        for k,v in d.items(): A[ri,k]=float(v)
        bb[ri]=float(ubv)
    bounds=[(lb.get(i,0.0),ub.get(i,None)) for i in range(N)]
    res=linprog(np.array([float(x) for x in nm.m['c']]),A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(nm.m['const'])+res.fun,res.x

def check_cut(sr,x,combi,k):
    from sqrtree_test import check_tuple_Ck
    return check_tuple_Ck(sr,x,combi,k)
from sqrtree_test import check_tuple_Ck, check_tuple_S1

def sep_active(nm,x,active,kmax=4):
    sr=nm.sr; allstr=nm.prim_strata+list(active)
    best=None
    for k in range(2,kmax+1):
        for combi in combinations_with_replacement(allstr,k):
            if all(sr.is_prim(s) for s in combi): continue
            r=check_tuple_Ck(sr,x,combi,k)
            if r and r[0]>1e-6:
                if best is None or r[0]>best[0]: best=r
    for s0 in active:
        for h in range(1,10):
            r=check_tuple_S1(sr,x,s0,h)
            if r and r[0]>1e-6:
                if best is None or r[0]>best[0]: best=r
    return best

def sep_all(nm,x):
    sr=nm.sr; allstr=nm.prim_strata+nm.dec_strata
    best=None
    for k in range(2,4):
        for combi in combinations_with_replacement(allstr,k):
            if all(sr.is_prim(s) for s in combi): continue
            r=check_tuple_Ck(sr,x,combi,k)
            if r and r[0]>1e-6:
                if best is None or r[0]>best[0]: best=r
    for s0 in nm.dec_strata:
        for h in range(1,10):
            r=check_tuple_S1(sr,x,s0,h)
            if r and r[0]>1e-6:
                if best is None or r[0]>best[0]: best=r
    return best

def solve_tree(nm,maxnodes=1000,verbose=False):
    stats={'nodes':0,'leaves':0,'xleaves':0,'infeas':0,'maxd':0}
    def rec(active,fixed0,extra_rows,lb,ub):
        stats['nodes']+=1
        if stats['nodes']>maxnodes: raise RuntimeError('maxnodes')
        lb=dict(lb); ub=dict(ub)
        for (u,r) in fixed0:
            for i in nm.bv.get((r,u),[]): ub[i]=0.0
        rows=list(nm.base_rows)+extra_rows
        for (u,r) in active:
            d={i:-1.0 for i in nm.bv.get((r,u),[])}
            if d: rows.append((d,-1.0))
        cuts_add=[]
        while True:
            val,x=solve_node(nm,rows,lb,ub)
            if val is None:
                stats['infeas']+=1; return ('INFEAS',)
            if val>=-1+1e-7:
                stats['leaves']+=1; return ('OK',val)
            sep=sep_active(nm,x,active)
            if sep is not None:
                diff,d,rhs,meta=sep
                rows.append(({i:F(v) for i,v in d.items()},rhs)); cuts_add.append((d,rhs)); continue
            un=set(nm.dec_strata)-set(active)-set(fixed0)
            if un:
                sepall=sep_all(nm,x)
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
                rec(active|{cand},fixed0,extra_rows+cuts_add,lb,ub)
                rec(active,fixed0|{cand},extra_rows+cuts_add,lb,ub)
                return ('BRANCH',)
            # no unassigned support: branch fractional x
            cand=None; best=1e-6
            for i in range(nm.N):
                v=x[i]; lo=lb.get(i,0.0); hi=ub.get(i,None)
                fl=int(np.floor(v)); ce=fl+1
                if v-fl>1e-6 and ce-v>1e-6:
                    fr=min(v-fl,ce-v)
                    if fr>best: best=fr; cand=i
                # also if at bound cap? integer upper? if variable bounds fractional? bounds always ints floors/ceils
            if cand is None:
                # all x integer; check negative integer feasible
                return ('INTNEG',val,tuple(int(round(z)) for z in x))
            stats['xleaves']+=1
            i=cand; v=x[i]; fl=int(np.floor(v)); ce=fl+1
            lb2=dict(lb); ub2=dict(ub); ub2[i]=float(fl)
            lb3=dict(lb); ub3=dict(ub); lb3[i]=float(ce)
            rec(active,fixed0,extra_rows+cuts_add,lb2,ub2)
            rec(active,fixed0,extra_rows+cuts_add,lb3,ub3)
            return ('BRANCHX',)
    try: res=rec(set(),set(),[],{}, {})
    except RuntimeError: res=('MAX',)
    return res,stats

if __name__=='__main__':
    p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4]))
    nm=NodeModel(p,lam,mu,op); t0=time.time()
    res,st=solve_tree(nm,maxnodes=int(sys.argv[5]) if len(sys.argv)>5 else 1000)
    print(res if res[0]!='INTNEG' else res[:2],st,'time',time.time()-t0)
