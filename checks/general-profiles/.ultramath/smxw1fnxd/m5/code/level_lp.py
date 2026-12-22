import itertools, numpy as np
from math import comb
from scipy.optimize import linprog
from code.ns import Phi, Bfun

def gen_types(p, q):
    """B = P cap L minus {m}: count at level1 is p_1-1, at level u>=2 is p_u."""
    b=[0]*(q+1)
    b[1]=p[1]-1
    for u in range(2,q): b[u]=p[u]
    supp=[u for u in range(1,q) if b[u]>0]
    types=[]
    for r in range(2,q+1):
        for comb_u in itertools.combinations_with_replacement(supp, r):
            cap=1
            for u in set(comb_u):
                nu=comb_u.count(u)
                cap*=comb(b[u]+nu-1, nu)
            types.append((r,comb_u,cap))
    return types

def solve_level_lp(q, p, rho=0, use_level_geom=True):
    n=sum(p[1:q])
    types=gen_types(p,q)
    # variable per (type, j)
    vars=[]
    for ti,(r,comb_u,cap) in enumerate(types):
        S=sum(comb_u)
        jlo=max(1, S-r+1) if use_level_geom else 1
        jhi=min(q, S+1) if use_level_geom else q
        # also exact r-sum level at least? j>=1
        for j in range(jlo, jhi+1):
            vars.append((ti,j))
    vidx={v:i for i,v in enumerate(vars)}
    Nv=len(vars)
    if Nv==0:
        return (n*(q-1)*(n-1)-n*sum((j-1)*p[j] for j in range(1,q))-Phi(q,n) if False else None), None
    # objective W0-Phi = nΔ - qD - Phi + rho (rho fixed)
    # Δ = (q-1)(n-1) - L_p + Σ_{ℓ=1}^{q-1}(q-ℓ)D_ℓ, D=Σ_ℓ D_ℓ
    # W0-Phi = n(q-1)(n-1)-nL_p-Phi + Σ_{ℓ=1}^{q-1}[n(q-ℓ)-q]D_ℓ - qD_q + rho
    Lp=sum((j-1)*p[j] for j in range(1,q))
    const=n*(q-1)*(n-1)-n*Lp-Phi(q,n)+rho
    c=np.zeros(Nv)
    for i,(ti,j) in enumerate(vars):
        c[i]= (n*(q-j)-q)
    A=[]; b=[]
    # type capacity
    bytype={}
    for i,(ti,j) in enumerate(vars):
        bytype.setdefault(ti,[]).append(i)
    for ti,(r,comb_u,cap) in enumerate(types):
        row=np.zeros(Nv)
        for i in bytype.get(ti,[]): row[i]=1
        A.append(row); b.append(cap)
    # sumset caps T_r <= B_r; and for r where no vars, 0<=B_r triv
    byr={}
    for i,(ti,j) in enumerate(vars):
        r=types[ti][0]
        byr.setdefault(r,[]).append(i)
    for r in range(2,q+1):
        row=np.zeros(Nv)
        for i in byr.get(r,[]): row[i]=1
        A.append(row); b.append(Bfun(n,r))
    # beta_{j,r} = sum over types length r at level j
    def beta_vec(r,j):
        row=np.zeros(Nv)
        for i,(ti,jj) in enumerate(vars):
            if types[ti][0]==r and jj==j: row[i]=1
        return row
    def hvec(w,r):
        row=np.zeros(Nv)
        for j in range(r, min(q, r+w-1)+1):
            row += beta_vec(r,j)
        return row
    def h1(w): return sum(p[j] for j in range(1,min(w,q-1)+1))-1
    for w in range(1,q):
        hw=max(0,h1(w))
        for r in range(2,q+1):
            if r==2:
                A.append(2*hvec(w,2)); b.append((hw+1)*hw)
            else:
                A.append(r*hvec(w,r)-(hw+r-1)*hvec(w,r-1)); b.append(0.0)
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=[(0,None)]*Nv,method='highs')
    if not res.success:
        return None,res.message
    return const+res.fun, (res, vars, types)

if __name__=="__main__":
    for p in [[0,1,0,4,0,0,0],[0,1,2,0,0,0,0],[0,2,1,1,0,0,0],[0,1,1,1,1,0,0]]:
        q=7;n=sum(p[1:q])
        val,info=solve_level_lp(q,p)
        print(p,"n",n,"val",val)
        if info:
            res,vars,types=info
            for i,x in enumerate(res.x):
                if x>1e-7:
                    ti,j=vars[i]; r,cu,cap=types[ti]
                    print("  var",r,cu,"j",j,"=",x,"cap",cap)
