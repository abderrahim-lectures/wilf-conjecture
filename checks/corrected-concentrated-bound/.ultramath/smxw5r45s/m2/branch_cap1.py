import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/scripts')
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from q8model import build_model
import add_ineq as AI

def make_model(p,lam,mu,op):
    m=build_model(p,lam,mu,op,with_C=False); N=m['N']
    rows=list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)
    A=np.zeros((len(rows),N)); bb=np.zeros(len(rows))
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    # cap1 type groups
    cap1=[]
    for ti,T in enumerate(m['types']):
        if T[2]==1:
            idxs=[i for i,(tt,jj) in enumerate(m['vars']) if tt==ti]
            if idxs: cap1.append((ti,idxs))
    return m,A,bb,cap1

def solve_lp(m,A,bb,fixed):
    N=m['N']; c=np.array([float(x) for x in m['c']])
    bounds=[(0,None)]*N
    for i,val in fixed.items(): bounds[i]=(val,val)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(m['const'])+res.fun,res

def branch(p,lam,mu,op,target=-1.0,maxnodes=20000):
    m,A,bb,cap1=make_model(p,lam,mu,op)
    nodes=[0]
    # We need min over all assignments; recursive: at node LP lb; if lb>=target prune with lb.
    # If LP has fractional cap1 group, branch on its possible outcomes.
    def rec(fixed):
        nodes[0]+=1
        if nodes[0]>maxnodes: return None
        lb,res=solve_lp(m,A,bb,fixed)
        if lb is None: return None
        if lb>=target: return lb
        # find fractional cap1 group
        chosen=None
        for ti,idxs in cap1:
            # skip if any fixed already (group decided)
            if any(i in fixed for i in idxs): continue
            vals=[res.x[i] for i in idxs]
            if sum(vals)>1e-7 and max(vals)<1-1e-7:
                chosen=(ti,idxs); break
        if chosen is None:
            # all cap1 groups are 0/1-integer at solution
            # If support constraints not fully fixed, LP bound is valid for this leaf? 
            # Since cap1 groups integral at LP optimum, no further cap1 branching needed.
            return lb
        ti,idxs=chosen
        # branch: group = 0 (all absent) or 1 at one of its levels
        best=None
        children=[{}] + [{i:1} for i in idxs]
        # for child j: fix i=1, others 0
        for ci in range(len(children)):
            nf=dict(fixed)
            if ci==0:
                for i in idxs: nf[i]=0
            else:
                for k,i in enumerate(idxs): nf[i]=1 if k==ci-1 else 0
            v=rec(nf)
            if v is None: return None
            if best is None or v<best: best=v
            if best<=target: pass
        return best
    val=rec({})
    return val,nodes[0],m

bad=[((4,1,0,0,0,0),F(0),F(1,7),True),
     ((3,1,0,0,0,0),F(0),F(1,7),True),
     ((5,1,0,0,0,0),F(0),F(1,7),True),
     ((2,1,0,0,0,0),F(0),F(1,7),True)]
for p,l,mu,op in bad:
    val,nodes,m=branch(p,l,mu,op,target=-1.0,maxnodes=20000)
    print(p,'cap1 branch',val,'nodes',nodes,'cap1 types',sum(1 for T in m['types'] if T[2]==1),flush=True)
