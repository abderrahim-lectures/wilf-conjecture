import sys, time
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
sys.path.insert(0,'scripts')
from q9model import build_model
import add_ineq9 as AI, add_strong as AS
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def make(p,lam,mu,op):
    m=build_model(p,lam,mu,op,with_C=False)
    rows=list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)+AS.add_strong_rows(m)+AS.add_scaled_rows(m)
    best={}
    for d,ub in rows:
        key=tuple(sorted(d.items()))
        if key not in best or ub<best[key]: best[key]=ub
    rows=[(dict(k),v) for k,v in best.items()]
    # precompute aggregate vectors b_j and beta_{r,j}
    agg=[]
    for j in range(2,10):
        d={i:1 for i,(ti,jj) in enumerate(m['vars']) if jj==j}
        if d: agg.append(('b',(j,),d,sum(m['types'][ti][2] for ti,jj in m['vars'] if jj==j)))
    # beta aggregates
    for ti,T in enumerate(m['types']):
        pass
    from collections import defaultdict
    bv=defaultdict(dict)
    for i,(ti,jj) in enumerate(m['vars']):
        r=m['types'][ti][0]; bv[(r,jj)][i]=bv[(r,jj)].get(i,0)+1
    for (r,j),d in sorted(bv.items()):
        cap=sum(m['types'][ti][2] for i,(ti,jj) in enumerate(m['vars']) if jj==j and m['types'][ti][0]==r)
        agg.append(('beta',(r,j),d,cap))
    m['rows']=rows; m['agg']=agg; m['c']=[F(v) for v in m['c']]
    return m

def solve_lp(m,lb,ub,lo_rows=()):
    N=len(m['c']); rows=m['rows']; nrow=len(rows)+len(lo_rows)
    A=np.zeros((nrow,N)); b=np.zeros(nrow)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(u)
    for idx,(d,lbval,ubval) in enumerate(lo_rows):
        # dict d, sum <= ubval -> row, sum >= lbval -> -sum <= -lbval
        pass
    # simpler: pass list of (dict, ub) encoded
    return None

def solve(m,ineq,bounds):
    N=len(m['c'])
    rows=m['rows']+ineq
    M=len(rows); A=np.zeros((M,N)); b=np.zeros(M)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(u)
    res=linprog([float(x) for x in m['c']],A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(m['const'])+res.fun,res.x

def bb(m,maxnodes=2000):
    N=len(m['c']); caps=[float(m['types'][ti][2]) for ti,j in m['vars']]
    stack=[([], [(0,None)]*N)]; nodes=0; leaves=0
    while stack:
        ineq,bounds=stack.pop(); nodes+=1
        val,x=solve(m,ineq,bounds)
        if val is None or val>-1+1e-7:
            leaves+=1; continue
        # candidate aggregates: b_j integer. Compute L(x)=sum d_i x_i
        cand=None; bestfrac=0; bestkind=None
        for kind,a,d,cap in m['agg']:
            v=sum(float(co)*x[i] for i,co in d.items())
            # only branch if within [0,cap]
            if v< -1e-9 or v>cap+1e-9: continue
            fr=v-np.floor(v)
            if 1e-6<fr<1-1e-6:
                # prioritize b levels (kind=='b') and high j / large frac
                score=(1.0 if kind=='b' else 0.5)*(0.5+min(fr,1-fr))
                if score>bestfrac:
                    bestfrac=score; cand=(kind,a,d,cap,v); bestkind=kind
        if cand is None:
            # branch on fractional x, prioritize negative coeff high levels
            for i in range(N):
                v=x[i]; l,u=bounds[i]
                fr=v-np.floor(v)
                if 1e-6<fr<1-1e-6 and l is not None and (u is None or v<u-1e-6):
                    score=abs(float(m['c'][i]))*(0.5+min(fr,1-fr))
                    if score>bestfrac:
                        bestfrac=score; cand=('x',i,None,{i:1},caps[i],v); bestkind='x'
        if cand is None:
            leaves+=1; continue
        kind,a,d,cap,v=cand
        fl=float(np.floor(v)); ce=fl+1.0
        # branch L <= fl and L >= ce
        ineq1=ineq+[(d,fl)]
        ineq2=ineq+[({i:-co for i,co in d.items()},-ce)]
        # apply bounds if singleton
        if len(d)==1:
            (i,co),=d.items()
            if co==1:
                l,u=bounds[i]; bounds1=list(bounds); bounds1[i]=(l, min(u if u is not None else cap, fl))
                bounds2=list(bounds); bounds2[i]=(max(l,ce),u)
                stack.append((ineq,bounds1)); stack.append((ineq,bounds2))
                continue
        stack.append((ineq1,bounds)); stack.append((ineq2,bounds))
        if nodes>=maxnodes: return ('MAX',nodes,leaves,val)
    return ('OK',nodes,leaves,None)

if __name__=='__main__':
    cases=[((2,1,0,0,0,0,0),F(0),F(1,8),True),((2,1,0,0,0,0,0),F(1,8),F(1,8),False),((3,1,0,0,0,0,0),F(0),F(1,8),True),((4,2,0,0,0,0,0),F(0),F(1,8),True)]
    for p,lam,mu,op in cases:
        t0=time.time(); m=make(p,lam,mu,op); print('case',p,lam,mu,op,'N',len(m['c']),'rows',len(m['rows']),'agg',len(m['agg']))
        r=bb(m,maxnodes=500)
        print('  ',r,'time',time.time()-t0)
