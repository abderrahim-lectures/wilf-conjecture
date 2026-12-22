import itertools, numpy as np
from fractions import Fraction
from math import comb, floor, ceil
from scipy.optimize import linprog
from code.ns import Phi, Bfun

def types_for(b,q):
    supp=[u for u in range(1,q) if b[u]>0]
    types=[]
    for r in range(2,q+1):
        for comb_u in itertools.combinations_with_replacement(supp, r):
            cap=1
            for u in set(comb_u):
                nu=comb_u.count(u)
                cap*=comb(b[u]+nu-1,nu)
            types.append((r,comb_u,cap))
    return types

def type_level_range(r,comb_u,lam,mu,q):
    S=sum(comb_u); n1=comb_u.count(1)
    c1=n1+1-r
    if c1>=0: tmin=floor(S+c1*lam)
    else: tmin=floor(S+c1*mu)
    tmax=ceil(S+r-(r-1)*lam)-1
    return max(1,tmin), min(q,tmax)

def solve_typ(q,p,lam,mu,use_C=False):
    n=sum(p[1:q])
    b=[0]*(q); b[1]=p[1]-1
    for u in range(2,q): b[u]=p[u]
    Lp=sum((j-1)*p[j] for j in range(1,q))
    types=types_for(b,q)
    vars=[]  # (type_index, j)
    for ti,(r,cu,cap) in enumerate(types):
        lo,hi=type_level_range(r,cu,lam,mu,q)
        for j in range(lo,hi+1):
            vars.append((ti,j))
    Nv=len(vars)
    const=Fraction(n*(q-1)*(n-1))-n*Lp-Phi(q,n)+lam*n
    if Nv==0:
        return float(const), None
    c=np.array([float(n*(q-j)-q+lam) for (ti,j) in vars])
    A=[]; ub=[]
    # type caps
    bytype={}
    for i,(ti,j) in enumerate(vars): bytype.setdefault(ti,[]).append(i)
    for ti,(r,cu,cap) in enumerate(types):
        row=np.zeros(Nv)
        for i in bytype.get(ti,[]): row[i]=1
        A.append(row); ub.append(cap)
    # T_r caps
    byr={}
    for i,(ti,j) in enumerate(vars): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,q+1):
        row=np.zeros(Nv)
        for i in byr.get(r,[]): row[i]=1
        A.append(row); ub.append(int(Bfun(n,r)))
    # beta_{j,r} coefficient vectors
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
                A.append(2*hvec(w,2)); ub.append((H1+1)*H1)
            else:
                A.append(r*hvec(w,r)-(H1+r-1)*hvec(w,r-1)); ub.append(0.0)
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(ub),bounds=[(0,None)]*Nv,method='highs')
    if not res.success: return None,None
    return float(const)+res.fun,(res,vars,types)

if __name__=="__main__":
    from code.multiset_bound2 import breakpoints
    bps=breakpoints(7)
    for p in [[0,2,1,0,0,0,0],[0,1,2,0,0,0,0],[0,2,0,0,0,0,0]]:
        best=None
        for lam,mu in zip(bps,bps[1:]):
            val,info=solve_typ(7,p,lam,mu)
            if val is not None and (best is None or val<best[0]):
                best=(val,lam,mu,info)
        print(p,"best",None if best is None else (round(best[0],4),str(best[1]),str(best[2])))
        if best and best[0]<0:
            res,vars,types=best[3]
            for i,x in enumerate(res.x):
                if x>1e-7:
                    ti,j=vars[i]; r,cu,cap=types[ti]
                    print("   ",r,cu,"j",j,"=",round(x,3),"cap",cap)
