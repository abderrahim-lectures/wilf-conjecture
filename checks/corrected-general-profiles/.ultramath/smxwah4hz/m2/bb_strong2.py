import sys,time
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model
from scipy.optimize import linprog
import numpy as np
from strong_rows import Strata

def solve_node(m,rows,lb,ub,target=-1.0):
    TOT=m['TOT']
    A_rows=rows
    # bounds list
    bounds=[]
    for i in range(TOT):
        l=lb.get(i,0.0); u=ub.get(i,None)
        bounds.append((l,u))
    if len(rows)==0: return float(m['const']),None
    A=np.zeros((len(rows),TOT)); bb=np.zeros(len(rows))
    for ri,(d,ubv) in enumerate(rows):
        for k,v in d.items(): A[ri,k]=float(v)
        bb[ri]=float(ubv)
    c=np.array([float(x) for x in m['c']])
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(m['const'])+res.fun,res

def bb(m,rows,maxnodes=5000,target=-1.0):
    N=m['N']; TOT=m['TOT']; P=m['P']
    # store (lb,ub)
    stack=[({}, {i:(0.0 if i>=N else None) for i in range(TOT)})]
    # simpler: ub z explicitly 1, x None; lb 0
    stack=[({}, {i:1.0 for i in range(N,TOT)})]
    nodes=0; leaves=0; maxd=0
    while stack:
        lb,ub=stack.pop(); nodes+=1; maxd=max(maxd,len(lb))
        val,res=solve_node(m,rows,lb,ub,target)
        if val is None:
            # infeasible leaf? check exact later; treat as leaf for exploration
            leaves+=1; continue
        if val>=target+1e-7:
            leaves+=1; continue
        # choose z fractional first
        cand=None; kind=None; best=1e-6
        for i in range(N,TOT):
            if i in lb and ub.get(i,1)-lb[i]<0.5: continue
            v=res.x[i]
            lo=lb.get(i,0.0); hi=ub.get(i,1.0)
            fr=min(v-lo,hi-v)
            if fr>best: best=fr; cand=i; kind='z'
        if cand is None:
            # branch on x fractional (or x at bound? )
            for i in range(N):
                v=res.x[i]
                fl=int(np.floor(v)); ce=fl+1
                if v-fl>1e-6 and ce-v>1e-6:
                    fr=min(v-fl,ce-v)
                    if fr>best: best=fr; cand=i; kind='x'
            if cand is None:
                # integer solution? If val<target and all vars integer, should not happen for true? 
                return ('INTNEG',nodes,leaves,val,res.x[:10])
        i=cand; v=res.x[i]
        if kind=='z':
            stack.append((lb,{**ub,i:0.0}))
            stack.append(({**lb,i:1.0},ub))
        else:
            fl=int(np.floor(v)); ce=fl+1
            stack.append((lb,{**ub,i:float(fl)}))
            stack.append(({**lb,i:float(ce)},ub))
        if nodes>maxnodes: return ('MAX',nodes,leaves,val,maxd)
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
