import itertools, numpy as np
from math import comb, floor, ceil
from fractions import Fraction
from scipy.optimize import linprog
from code.ns import Phi, Bfun

def gen_types(p, q):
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

def breakpoints(q):
    bps={Fraction(0),Fraction(1)}
    for r in range(2,q+1):
        for n1 in range(0,r+1):
            # t_min = floor(S + (n1+1-r) alpha) crosses at alpha = k/(r-n1-1) when denom>0
            den = r-n1-1
            if den>0:
                for k in range(0,den+1):
                    bps.add(Fraction(k,den))
            # t_max uses (r-1) alpha: breakpoints k/(r-1)
        for k in range(0,r):
            bps.add(Fraction(k,r-1)) if r>1 else None
    return sorted(bps)

def solve_interval(q,p,lam,mu):
    """LP relaxation for alpha=rho/m in [lam,mu), using safe level ranges."""
    n=sum(p[1:q])
    types=gen_types(p,q)
    vars=[]; bounds=[]
    for ti,(r,comb_u,cap) in enumerate(types):
        S=sum(comb_u); n1=comb_u.count(1)
        # union over alpha in [lam,mu) of t_min<=j<=t_max (relaxed)
        # t_min(alpha)=floor(S+(n1+1-r)alpha) monotone; coeff c1=n1+1-r
        c1=n1+1-r
        if c1>=0:
            tmin_lo=floor(S+c1*lam)  # at lam
            tmin_hi=floor(S+c1*mu)  # not attained at mu maybe; use floor at mu (upper, smaller? c1>=0 so floor increases; union min at lam)
            tmin=tmin_lo
        else:
            # decreasing: min at mu (use floor at mu; safe since alpha<mu => floor >= floor at mu? if decreasing, at alpha<mu value > at mu, floor >= floor(at mu))
            tmin=floor(S+c1*mu)
        # t_max(alpha)=ceil(S+r-(r-1)alpha)-1 decreasing in alpha; max at lam
        tmax=ceil(S+r-(r-1)*lam)-1
        tmin=max(tmin,1); tmax=min(tmax,q)
        for j in range(tmin,tmax+1):
            vars.append((ti,j))
    if not vars:
        return None
    vidx={v:i for i,v in enumerate(vars)}
    Nv=len(vars)
    Lp=sum((j-1)*p[j] for j in range(1,q))
    # objective W0-Phi = n(q-1)(n-1)-nLp-Phi + sum (n(q-j)-q) D_ell + rho
    # rho >= lam*(n+D) = lam*n + lam*D  (D=sum x)
    const=Fraction(n*(q-1)*(n-1)) - n*Lp - Phi(q,n) + lam*n
    c=np.zeros(Nv)
    for i,(ti,j) in enumerate(vars):
        c[i]=float(n*(q-j)-q + lam)
    A=[]; b=[]
    bytype={}; byr={}; byj={}
    for i,(ti,j) in enumerate(vars):
        bytype.setdefault(ti,[]).append(i)
        r=types[ti][0]; byr.setdefault(r,[]).append(i)
    for ti,(r,comb_u,cap) in enumerate(types):
        row=np.zeros(Nv)
        for i in bytype.get(ti,[]): row[i]=1
        A.append(row); b.append(cap)
    for r in range(2,q+1):
        row=np.zeros(Nv)
        for i in byr.get(r,[]): row[i]=1
        A.append(row); b.append(Bfun(n,r))
    # beta_{j,r}
    def beta_vec(r,j):
        row=np.zeros(Nv)
        for i,(ti,jj) in enumerate(vars):
            if types[ti][0]==r and jj==j: row[i]=1
        return row
    # cache
    bv={(r,j):beta_vec(r,j) for r in range(2,q+1) for j in range(1,q+1)}
    def hvec(w,r):
        row=np.zeros(Nv)
        for j in range(r, min(q, r+w-1)+1):
            row += bv[(r,j)]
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
    if not res.success: return None
    return float(const)+res.fun, res, vars, types

def best_for_profile(q,p,verbose=False):
    bps=breakpoints(q)
    best=None
    for lam,mu in zip(bps,bps[1:]):
        r=solve_interval(q,p,lam,mu)
        if r is None: continue
        val,res,vars,types=r
        if best is None or val<best[0]:
            best=(val,lam,mu,res,vars,types)
    return best

if __name__=="__main__":
    tests=[[0,1,2,0,0,0,0],[0,2,1,1,0,0,0],[0,1,1,1,1,0,0],[0,1,0,4,0,0,0],[0,2,0,0,0,0,0]]
    for p in tests:
        n=sum(p[1:7])
        best=best_for_profile(7,p)
        print(p,"n",n,"best",None if best is None else best[:3])
