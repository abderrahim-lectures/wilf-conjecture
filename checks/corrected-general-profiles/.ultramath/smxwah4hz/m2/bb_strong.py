import sys,time
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model
from scipy.optimize import linprog
import numpy as np
from strong_rows import Strata

def solve_fixed(m,rows,fixed,target=-1.0):
    # fixed z index->0/1 (z indices N..TOT-1)
    TOT=m['TOT']
    free=[i for i in range(TOT) if i not in fixed]
    pos={old:k for k,old in enumerate(free)}
    nv=len(free)
    if nv==0:
        # check feasibility of rows (none x vars?) likely constant
        val=m['const']
        for d,ub in rows:
            pass
        return val,None
    c=np.array([float(m['c'][old]) for old in free])
    A=np.zeros((len(rows),nv)); bb=np.zeros(len(rows))
    for ri,(d,ub) in enumerate(rows):
        rhs=float(ub)
        for old,v in d.items():
            if old in fixed: rhs-=float(v)*fixed[old]
            else: A[ri,pos[old]]=float(v)
        bb[ri]=rhs
    bounds=[(0,None)]*nv
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    # reconstruct x for z free variables
    xfull=np.zeros(TOT)
    for old in fixed: xfull[old]=fixed[old]
    for old,k in pos.items(): xfull[old]=res.x[k]
    return float(m['const'])+res.fun,(xfull,res)

def bb(m,rows,maxnodes=5000,target=-1.0,verbose=False):
    N=m['N']; TOT=m['TOT']; P=m['P']
    stack=[{}]; nodes=0; leaves=0; maxd=0; bad=None
    while stack:
        fixed=stack.pop(); nodes+=1; maxd=max(maxd,len(fixed))
        val,sol=solve_fixed(m,rows,fixed,target)
        if val is None:
            bad=('INFEAS',fixed,val); break
        if val>=target+1e-7:
            leaves+=1; continue
        xfull,res=sol
        # find fractional z
        cand=None; best=0
        for z in range(P):
            idx=N+z
            if idx in fixed: continue
            v=xfull[idx]
            frac=min(v,1-v)
            if frac>1e-6 and frac>best: best=frac; cand=z
        if cand is None:
            # branch on fractional x maybe? For now fail
            fracx=[(i,xfull[i]) for i in range(N) if abs(xfull[i]-round(xfull[i]))>1e-5]
            return ('FRACX',nodes,leaves,val,fracx[:3],fixed)
        idx=N+cand
        stack.append({**fixed,idx:0})
        stack.append({**fixed,idx:1})
        if nodes>maxnodes: return ('MAX',nodes,leaves,val,maxd,None)
    if bad: return bad
    return ('OK',nodes,leaves,maxd,None)

if __name__=='__main__':
    hard=[((5,1,0,0,0,0,0),'0','1/8',1),((5,1,0,0,0,0,0),'0','0',0),
    ((4,1,0,0,0,0,0),'0','1/8',1),((4,2,0,0,0,0,0),'0','1/8',1),((4,1,0,0,0,0,0),'0','0',0),
    ((3,2,0,0,0,0,0),'0','1/8',1),((3,1,0,0,0,0,0),'0','1/8',1),((3,1,0,0,0,0,0),'0','0',0),
    ((2,1,0,0,0,0,0),'0','1/8',1),((2,1,0,0,0,0,0),'1/8','1/8',0),((2,1,0,0,0,0,0),'1/8','1/7',1),((2,1,0,0,0,0,0),'1/7','1/7',0),((2,1,0,0,0,0,0),'1/7','1/6',1)]
    for p,ls,ms,op in hard:
        p=tuple(p); lam=F(ls); mu=F(ms); op=bool(op)
        t0=time.time()
        m=build_model(p,lam,mu,op,with_C=True); rows=list(m['rows']); sr=Strata(m)
        sr.add_C2_rows(rows); sr.add_S1_rows(rows)
        r=bb(m,rows,maxnodes=5000)
        print(p,ls,ms,op,r[:4],'time %.1f'%(time.time()-t0),flush=True)
