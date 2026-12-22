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

class NodeModel:
    def __init__(self,p,lam,mu,op):
        self.p=p; self.lam=lam; self.mu=mu; self.op=op
        m=build_model(p,lam,mu,op,with_C=False)
        rows=list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)
        sr=Strata(m)
        sr.add_C2_rows(rows,primitive_only=True); sr.add_S1_rows(rows,primitive_only=True)
        for k in range(3,10): sr.add_Ck_rows(rows,k=k,primitive_only=True)
        add_one_dec_all_rows(sr,rows,kmax=9)
        self.m=m; self.sr=sr; self.base_rows=rows
        self.N=m['N']; self.bv=sr.bv
        # strata list
        self.dec_strata=[s for s in sr.strata if not sr.is_prim(s)]
        self.prim_strata=[s for s in sr.strata if sr.is_prim(s)]
        # map vars by stratum
    def solve(self,rows,bounds_ub=None):
        N=self.N
        if N==0: return float(self.m['const']),None
        A=np.zeros((len(rows),N)); bb=np.zeros(len(rows))
        for ri,(d,ub) in enumerate(rows):
            for k,v in d.items(): A[ri,k]=float(v)
            bb[ri]=float(ub)
        ub=[None]*N
        if bounds_ub:
            for i,v in bounds_ub.items(): ub[i]=v
        res=linprog(np.array([float(x) for x in self.m['c']]),A_ub=A,b_ub=bb,bounds=[(0,u) for u in ub],method='highs')
        if not res.success: return None,None
        return float(self.m['const'])+res.fun,res.x

def lhs_val(sr,x,d):
    return sum(float(v)*x[i] for i,v in d.items())

def check_tuple_Ck(sr,x,combi,k,refine=True):
    q=9; m=sr.m; lam=m['lam']; mu=m['mu']
    U=sum(s[0] for s in combi); t=sum(s[1] for s in combi)
    if t>q: return None
    low_max=ffloor(F(U)-F(k-1)*mu)-1 if refine else U-k
    high_min=fceil(F(U+k)-F(k-1)*lam) if refine else U+k
    d={}; const=F(0)
    for ss in combi:
        dd,cc=sr.size_expr(ss); const+=cc
        for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
    for j in range(t,q+1):
        if j<=low_max or j>=high_min:
            for i,vv in sr.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
    rhs=sr.B(t)+F(k-1)-const
    val=lhs_val(sr,x,d)
    return (val-float(rhs),d,rhs,(k,combi,U,t))

def check_tuple_S1(sr,x,s0,h,refine=True):
    q=9; m=sr.m; lam=m['lam']
    b1=sr.b.get(1,0)
    if b1<=0: return None
    u,r=s0; t=r+h
    if t>q: return None
    jlo=u+h; jhi=u+2*h
    if refine: jhi=min(jhi,fceil(F(u+1+2*h)-F(h+1)*lam)-1)
    d={}; const=F(0)
    dd,cc=sr.size_expr(s0); const+=cc
    for i,vv in dd.items(): d[i]=d.get(i,F(0))+vv
    const+=F(h*b1-h)
    for j in range(t,q+1):
        if j<jlo or j>jhi:
            for i,vv in sr.beta_expr(t,j).items(): d[i]=d.get(i,F(0))+vv
    rhs=sr.B(t)-const
    val=lhs_val(sr,x,d)
    return (val-float(rhs),d,rhs,('S1',s0,h,u,t))

def separate_active(nm,x,active):
    sr=nm.sr; prim=nm.prim_strata; act=list(active)
    allstr=prim+act
    # pairs/triples up to k=3? all k up to maybe 5 with active count small
    best=None
    for k in range(2,5):
        for combi in combinations_with_replacement(allstr,k):
            # require at least one dec? primitive-only already in base, skip
            if all(sr.is_prim(s) for s in combi): continue
            # all dec strata in active by construction
            r=check_tuple_Ck(sr,x,combi,k)
            if r and r[0]>1e-6:
                if best is None or r[0]>best[0]: best=r
    for s0 in act:
        for h in range(1,10):
            r=check_tuple_S1(sr,x,s0,h)
            if r and r[0]>1e-6:
                if best is None or r[0]>best[0]: best=r
    return best

def separate_all(nm,x):
    """Find violated conditional tuple among all strata (used to pick branch stratum)."""
    sr=nm.sr; allstr=nm.prim_strata+nm.dec_strata
    best=None
    for k in range(2,5):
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

def solve_tree(nm,maxnodes=200,verbose=False):
    nodes=0; leaves=0
    def rec(rows_active, active, inactive, extra_rows):
        nonlocal nodes,leaves
        nodes+=1
        if nodes>maxnodes: raise RuntimeError('maxnodes')
        # build variable upper bounds for inactive strata
        ub={}
        for (u,r) in inactive:
            for i in nm.bv.get((r,u),[]): ub[i]=0.0
        rows=list(nm.base_rows)+extra_rows
        # active nonempty rows
        for (u,r) in active:
            d={i:-1.0 for i in nm.bv.get((r,u),[])}
            if d: rows.append((d,-1.0))
        # add active cuts iteratively
        cuts=[]
        while True:
            val,x=nm.solve(rows,ub)
            if val is None: return ('INFEAS',nodes,leaves,None)
            if val>=-1+1e-7:
                leaves+=1
                return ('OK',nodes,leaves,val)
            sep=separate_active(nm,x,active)
            if sep is not None:
                diff,d,rhs,meta=sep
                # add cut
                rows.append(({i:F(v) for i,v in d.items()},rhs))
                cuts.append(meta)
                continue
            # no active cut; choose branch from all violated tuple or any unassigned
            un=set(nm.dec_strata)-set(active)-set(inactive)
            if not un:
                return ('UNRES',nodes,leaves,val,None)
            # find violated potential cut all strata
            sepall=separate_all(nm,x)
            cand=None
            if sepall is not None:
                meta=sepall[3]
                ss= meta[1] if meta[0]=='S1' else meta[1]
                decs=[s for s in ss if not nm.sr.is_prim(s)]
                decs=[s for s in decs if s in un]
                if decs:
                    # choose one with largest coefficient or first
                    cand=decs[0]
            if cand is None:
                # choose unassigned stratum with positive beta in x? else first
                pos=[(u,r) for (u,r) in un if any(x[i]>1e-7 for i in nm.bv.get((r,u),[]))]
                cand=(pos[0] if pos else sorted(un)[0])
            # branch active vs inactive
            r1=rec(None,active|{cand},inactive,extra_rows+[{i:F(0) for i in []} if False else []][:0])
            # easier pass per-branch extra? We'll structure below
            return ('BRANCH',nodes,leaves,val,cand)
    # implement manual recursion returning tree unknown; for test just count via stack
    # rewrite iterative
    return None

# simpler recursive with extra rows lists passed
def solve_tree2(nm,maxnodes=500,verbose=False):
    nodes=0; leaves=0; maxdepth=0
    def rec(active,fixed0,extra_rows):
        nonlocal nodes,leaves,maxdepth
        nodes+=1; maxdepth=max(maxdepth,len(active)+len(fixed0))
        if nodes>maxnodes: raise RuntimeError('maxnodes')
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
            if val is None: return ('INFEAS',nodes,leaves,maxdepth,None)
            if val>=-1+1e-7:
                leaves+=1; return ('OK',nodes,leaves,maxdepth,val)
            sep=separate_active(nm,x,active)
            if sep is not None:
                diff,d,rhs,meta=sep
                rows.append(({i:F(v) for i,v in d.items()},rhs))
                cuts_add.append((d,rhs))
                continue
            un=set(nm.dec_strata)-set(active)-set(fixed0)
            if not un:
                return ('UNRES',nodes,leaves,maxdepth,val)
            sepall=separate_all(nm,x)
            cand=None
            if sepall is not None:
                meta=sepall[3]
                ss=meta[1] if meta[0]=='S1' else meta[1]
                if meta[0]=='S1':
                    decs=[meta[1]] if not nm.sr.is_prim(meta[1]) else []
                else:
                    decs=[s for s in meta[1] if not nm.sr.is_prim(s)]
                decs=[s for s in decs if s in un]
                if decs: cand=decs[0]
            if cand is None:
                pos=[(u,r) for (u,r) in un if any(x[i]>1e-7 for i in nm.bv.get((r,u),[]))]
                cand=(pos[0] if pos else sorted(un)[0])
            r1=rec(active|{cand},fixed0,extra_rows+cuts_add)
            r0=rec(active,fixed0|{cand},extra_rows+cuts_add)
            return ('BRANCH',r1,r0,cand)
    try:
        res=rec(set(),set(),[])
    except RuntimeError as e:
        return ('MAX',nodes,leaves,maxdepth,None)
    return res

if __name__=='__main__':
    p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4]))
    nm=NodeModel(p,lam,mu,op)
    t0=time.time()
    res=solve_tree2(nm,maxnodes=int(sys.argv[5]) if len(sys.argv)>5 else 500)
    
    if res[0]=='BRANCH':
        # traverse counts
        def stats(t):
            if t[0]=='BRANCH':
                a=stats(t[1]); b=stats(t[2]); return (a[0]+b[0],a[1]+b[1],max(a[2],b[2]))
            return (1,1 if t[0]=='OK' else 0,0)
        print('BRANCH stats nodes/ok' ,stats(res),'time',time.time()-t0)
    else:
        print('result',res[:4],'time',time.time()-t0)
