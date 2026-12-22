import itertools, numpy as np
from fractions import Fraction
from math import comb, floor, ceil
from scipy.optimize import milp, LinearConstraint, Bounds
from code.ns import Phi, Bfun
from code.typ_lp import types_for, type_level_range

def solve_typ_milp(q,p,lam,mu,use_C=True,time_limit=30):
    n=sum(p[1:q])
    b=[0]*(q); b[1]=p[1]-1
    for u in range(2,q): b[u]=p[u]
    Lp=sum((j-1)*p[j] for j in range(1,q))
    types=types_for(b,q)
    vars=[]
    for ti,(r,cu,cap) in enumerate(types):
        lo,hi=type_level_range(r,cu,lam,mu,q)
        for j in range(lo,hi+1):
            vars.append((ti,j))
    Nv=len(vars)
    const=Fraction(n*(q-1)*(n-1))-n*Lp-Phi(q,n)+lam*n
    if Nv==0:
        return float(const),None
    c=np.array([float(n*(q-j)-q+lam) for (ti,j) in vars])
    A=[]; lb=[]; ub=[]
    # type caps
    bytype={}
    for i,(ti,j) in enumerate(vars): bytype.setdefault(ti,[]).append(i)
    for ti,(r,cu,cap) in enumerate(types):
        row=np.zeros(Nv)
        for i in bytype.get(ti,[]): row[i]=1
        A.append(row); lb.append(-np.inf); ub.append(float(cap))
    # T_r caps
    byr={}
    for i,(ti,j) in enumerate(vars): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,q+1):
        row=np.zeros(Nv)
        for i in byr.get(r,[]): row[i]=1
        A.append(row); lb.append(-np.inf); ub.append(float(Bfun(n,r)))
    # beta coefficient vectors
    bv={}
    for r in range(2,q+1):
        for j in range(1,q+1):
            row=np.zeros(Nv)
            for i,(ti,jj) in enumerate(vars):
                if types[ti][0]==r and jj==j: row[i]+=1
            bv[(r,j)]=row
    def hvec(w,r):
        row=np.zeros(Nv)
        for j in range(r, min(q,r+w-1)+1):
            row += bv[(r,j)]
        return row
    def h1(w): return sum(b[j] for j in range(1,min(w,q-1)+1))
    for w in range(1,q):
        H1=h1(w)
        for r in range(2,q+1):
            if r==2:
                A.append(2*hvec(w,2)); lb.append(-np.inf); ub.append(float((H1+1)*H1))
            else:
                A.append(r*hvec(w,r)-(H1+r-1)*hvec(w,r-1)); lb.append(-np.inf); ub.append(0.0)
    if not use_C:
        from scipy.optimize import linprog
        res=linprog(c,A_ub=np.array(A),b_ub=np.array(ub),bounds=[(0,None)]*Nv,method='highs')
        if not res.success: return None,None
        return float(const)+res.fun,(res,vars,types)
    # MILP with binaries for active (j,r) pairs among beta variables
    pairs=[(j,r) for r in range(2,q+1) for j in range(1,q+1) if np.any(bv[(r,j)]>0)]
    pid={pr:i for i,pr in enumerate(pairs)}
    Np=len(pairs)
    # also strata r=1 fixed b_j
    M=float(sum(Bfun(n,r) for r in range(2,q+1))+sum(b)+10)
    # variable vector: [x (Nv), z (Np)]
    total=Nv+Np
    rows=[]; lbs=[]; ubs=[]
    def add(row,l,u): rows.append(row); lbs.append(l); ubs.append(u)
    for row,l,u in zip(A,lb,ub):
        add(np.concatenate([row,np.zeros(Np)]),l,u)
    # beta_{j,r} <= B_r z_{j,r}
    for (j,r),pi in pid.items():
        row=np.zeros(total); row[:Nv]+=bv[(r,j)]; row[Nv+pi]=-float(Bfun(n,r))
        add(row,-np.inf,0.0)
    # (C) constraints
    # strata: r=1 fixed at levels j with b[j]>0; r>=2 pairs in pairs
    strata=[]  # (u,r, pi or None, fixed)
    for j in range(1,q):
        if b[j]>0: strata.append((j,1,None,b[j]))
    for (j,r) in pairs:
        strata.append((j,r,pid[(j,r)],None))
    for ia in range(len(strata)):
        u,r,pia,fixa=strata[ia]
        for ib in range(ia,len(strata)):
            v,s,pib,fixb=strata[ib]
            t=r+s
            # sum_{j=t}^{min(q,u+v-2)} beta_{j,t}
            row_sum=np.zeros(Nv)
            if t<=q:
                for j in range(t, min(q,u+v-2)+1):
                    if (t,j) in bv and (j,t) in pid:
                        row_sum += bv[(t,j)]
            Bt=float(Bfun(n,t)) if t<=q+5 else 1e12
            const_beta=0.0
            if r==1: const_beta+=fixa
            if s==1: const_beta+=fixb
            row=np.zeros(total); row[:Nv]+=row_sum
            # add beta terms using keyed bv[(r,u)], bv[(s,v)]
            if r>=2:
                row[:Nv]+=bv[(r,u)]
            if s>=2:
                row[:Nv]+=bv[(s,v)]
            # Actually bv[(r,u)] means key (r,j=u); our bv dict keyed (r,j)! yes.
            # conditional big-M
            if r>=2 and s>=2:
                row[Nv+pia]+=M; row[Nv+pib]+=M
                add(row,-np.inf,Bt+1.0+2*M-const_beta)
            elif r>=2 and s==1:
                row[Nv+pia]+=M
                add(row,-np.inf,Bt+1.0+M-const_beta)
            elif r==1 and s>=2:
                row[Nv+pib]+=M
                add(row,-np.inf,Bt+1.0+M-const_beta)
            else:
                add(row,-np.inf,Bt+1.0-const_beta)
    integrality=np.concatenate([np.zeros(Nv),np.ones(Np)])
    bounds=Bounds(np.zeros(total), np.concatenate([np.full(Nv,np.inf),np.ones(Np)]))
    res=milp(c_full:=np.concatenate([c,np.zeros(Np)]),integrality=integrality,bounds=bounds,
             constraints=LinearConstraint(np.array(rows),np.array(lbs),np.array(ubs)),options={'time_limit':time_limit})
    if res.x is None: return None,None
    return float(const)+res.fun,(res,vars,types,pairs)

if __name__=="__main__":
    from code.multiset_bound2 import breakpoints
    bps=breakpoints(7)
    for p in [[0,2,1,0,0,0,0],[0,1,2,0,0,0,0],[0,2,0,0,0,0,0]]:
        best=None
        for lam,mu in zip(bps,bps[1:]):
            val,info=solve_typ_milp(7,p,lam,mu,use_C=True,time_limit=20)
            if val is not None and (best is None or val<best[0]):
                best=(val,lam,mu,info)
        print(p,"best",None if best is None else (round(best[0],4),str(best[1]),str(best[2])), flush=True)
        if best and best[0]<0:
            res,vars,types,pairs=best[3]
            for i,(ti,j) in enumerate(vars):
                if res.x[i]>1e-7:
                    r,cu,cap=types[ti]
                    print("   ",r,cu,"j",j,"=",round(res.x[i],3),"cap",cap)
