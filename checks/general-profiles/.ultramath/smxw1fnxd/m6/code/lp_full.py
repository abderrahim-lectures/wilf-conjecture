import numpy as np
from scipy.optimize import linprog
from math import comb
from fractions import Fraction
from functools import lru_cache

def phi(q,n): return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))
def B(q,n,r): return comb(n+r-2,r)

def compositions(total, parts):
    # weak compositions of total into parts
    if parts==1:
        yield (total,); return
    for i in range(total+1):
        for rest in compositions(total-i, parts-1):
            yield (i,)+rest

def build_lp(q,p,lam,mu=None,strict=False,use_cap=True,verbose=False,alpha_sample=None):
    """p: list p1..p_{q-1}; interval [lam,mu] (Fraction). strict: use rho > lam*(n+D) if lam>0 else rho>=1."""
    if mu is None: mu=lam
    p=list(p)+[0]*(q-1-len(p))
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    idx={}
    for r in range(2,q+1):
        for j in range(r,q+1):
            idx[(j,r)]=len(idx)
    nb=len(idx); irho=nb; nvar_base=nb+1
    # We'll build variable list: beta, rho, then y vars
    y_vars=[]  # list (type_tuple,r,t,cap)
    # generate types with positive capacity
    if use_cap:
        # active levels
        for r in range(2,q+1):
            for typ in compositions(r,q-1):
                n1=typ[0]
                # capacity
                cap=1
                # level1 count p1-1
                a=p[0]-1
                if n1>0:
                    if a<=0: cap=0
                    else: cap*=comb(a+n1-1,n1)
                for j in range(2,q):
                    nj=typ[j-1]
                    if nj>0:
                        pj=p[j-1]
                        if pj<=0: cap=0; break
                        cap*=comb(pj+nj-1,nj)
                if cap==0: continue
                S=sum(j*typ[j-1] for j in range(1,q))
                # use sample alpha in [lam,mu] for t_min/t_max (constant on open interval)
                alpha_s = mu if alpha_sample is None else alpha_sample
                coef=n1-r+1
                def floor_frac(num,den): return num//den
                tmin=S+floor_frac(coef*alpha_s.numerator, alpha_s.denominator)
                tmax=S+r-floor_frac((r-1)*alpha_s.numerator, alpha_s.denominator)-1
                lo=max(r,tmin); hi=min(q,tmax)
                if lo>hi: continue
                for t in range(lo,hi+1):
                    y_vars.append((typ,r,t,cap))
    ny=len(y_vars)
    nvar=nvar_base+ny
    c=np.zeros(nvar)
    for (j,r),k in idx.items():
        c[k] = -q + (n*(q-j) if j<=q-1 else 0)
    c[irho]=1.0
    const = n*(n-1)*(q-1) - phi(q,n) - n*Lp
    A=[]; b=[]
    # Macaulay
    def h_vec(r,w):
        v=np.zeros(nvar)
        for j in range(r, min(q,r+w-1)+1):
            v[idx[(j,r)]] += 1.0
        return v
    h1={w: sum(p[j-1] for j in range(1,min(w,q-1)+1))-1 for w in range(1,q)}
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            row=np.zeros(nvar)
            row += r*h_vec(r,w)
            if r-1==1:
                const_term=-(h1[w]+r-1)*h1[w]
                A.append(row); b.append(-const_term)
            else:
                row -= (h1[w]+r-1)*h_vec(r-1,w)
                A.append(row); b.append(0.0)
    # sumset caps
    for r in range(2,q+1):
        row=np.zeros(nvar)
        for j in range(r,q+1): row[idx[(j,r)]]+=1.0
        A.append(row); b.append(float(B(q,n,r)))
    # rho lower bound
    a_=lam.numerator; bb=lam.denominator
    # constraint: bb*rho - a_*D >= a_*n + (1 if strict)
    # convert to <=: -bb*rho + a_*D <= -rhs
    rhs=a_*n + (1 if strict else 0)
    if strict and a_==0: rhs=1
    row=np.zeros(nvar); row[irho]=-bb
    for k in range(nb): row[k]=a_
    A.append(row); b.append(float(-rhs))
    # capacity constraints
    if use_cap:
        # group y by type
        from collections import defaultdict
        groups=defaultdict(list)
        by_rt=defaultdict(list)
        for yi,(typ,r,t,cap) in enumerate(y_vars):
            var=nvar_base+yi
            groups[typ].append(var)
            by_rt[(t,r)].append((var,typ))
        # sum y <= cap per type (cap depends only type)
        for typ,vars_ in groups.items():
            row=np.zeros(nvar)
            for v in vars_: row[v]=1.0
            # find cap
            cap=next(cap for (ty,r,t,cap) in y_vars if ty==typ)
            A.append(row); b.append(float(cap))
        # beta_{t,r} <= sum y_{typ,t} (including zero if no type allowed)
        for r in range(2,q+1):
            for t in range(r,q+1):
                lst=by_rt.get((t,r),[])
                row=np.zeros(nvar)
                row[idx[(t,r)]]=1.0
                for v,typ in lst: row[v]-=1.0
                A.append(row); b.append(0.0)
    bounds=[(0,None)]*nvar
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=bounds,method='highs')
    if verbose: print("nvar",nvar,"ncons",len(A),"ny",ny)
    if not res.success:
        return None,res,idx,nvar_base,y_vars
    return res.fun+const, res, idx, nvar_base, y_vars

if __name__=="__main__":
    q=7
    for n in range(2,8):
        p=[n]+[0]*(q-2)
        print("n",n, end=": ")
        for lam in [Fraction(0),Fraction(1,6),Fraction(1,4),Fraction(1,3),Fraction(1,2),Fraction(2,3),Fraction(5,6)]:
            val,res,_,_,_=build_lp(q,p,lam,use_cap=True)
            print(str(lam),None if val is None else round(val,3), end="; ")
        print()
