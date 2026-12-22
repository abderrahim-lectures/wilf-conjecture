#!/usr/bin/env python3
"""Aggregated exact LP model for the base relaxation (cell and lambda-free)."""
from fractions import Fraction as F
from math import comb

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def Phi(q,n): return n*n - comb(n+q-2,q-1)
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Kfun(q,n): return n*(n-1)*(q-1) + comb(n+q-2,q-1) - n*n

def multiset_count(b,k):
    # number of k-multisets from b distinct elements
    if k==0: return 1
    if b<=0: return 0
    return comb(b+k-1,k)

def cap_dp(q,b):
    """C2[k][S2] = sum over multisets of size k from levels>=2 with sum S2
    of product multiset counts.  b: dict level->count (positive)."""
    Smax = 3*q+2
    dp = [[0]*(Smax+1) for _ in range(q+1)]
    dp[0][0]=1
    for u,bv in sorted(b.items()):
        if u<2 or bv<=0: continue
        ndp=[row[:] for row in dp]
        # multiply by (1 - z x^u)^(-bv) = sum_{n>=0} C(bv+n-1,n) z^n x^(u n)
        for k in range(q+1):
            for S in range(Smax+1):
                cur=dp[k][S]
                if not cur: continue
                maxn=min(q-k,(Smax-S)//u)
                for n in range(1,maxn+1):
                    ndp[k+n][S+u*n]+=cur*comb(bv+n-1,n)
        dp=ndp
    return dp

def build_agg(p,q,lam=None,mu=None,is_open=False,free=False):
    """If free=True, lambda-free windows and objective; else cell (lam,mu,is_open)."""
    p=tuple(p); n=sum(p)
    assert len(p)==q-1
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    b1=p[0]-1
    b={j:p[j-1] for j in range(2,q) if p[j-1]>0}
    dp=cap_dp(q,b)
    # groups: (r,lo,hi) -> capacity sum
    groups={}
    # r from 2..q; k = number of elements at levels >=2 (0..min(r,..)), S2
    for r in range(2,q+1):
        # k=0: all level 1, n1=r, S=r, c1=1
        # capacity multiset_count(b1,r)
        for k in range(0,r+1):
            n1=r-k
            ways1=multiset_count(b1,n1)
            if ways1==0: continue
            # S2 range
            for S2 in range(0,len(dp[0])):
                c2=dp[k][S2] if k<=q else 0
                if not c2: continue
                cap=ways1*c2
                S=S2+n1
                c1=n1+1-r  # = 1-k
                if free:
                    lo=max(r, S+min(0,c1), 2); hi=min(q, S+r-1)
                else:
                    tmin=S+(ffloor(F(c1)*lam) if c1>=0 else ffloor(F(c1)*mu))
                    tmax=S+r-1-ffloor(F((r-1))*lam)
                    lo=max(r,tmin,2); hi=min(q,tmax)
                if lo<=hi:
                    key=(r,lo,hi)
                    groups[key]=groups.get(key,0)+cap
    # variables
    vars_=[]; gvar={}
    for (r,lo,hi) in sorted(groups):
        if groups[(r,lo,hi)]<=0: continue
        idxs=[]
        for j in range(lo,hi+1):
            gvar[len(vars_)]=(r,lo,hi,j)
            vars_.append((r,lo,hi,j))
    N=len(vars_)
    if free:
        const=F(Kfun(q,n))-n*Lp
        coeff=[F(n*(q-j)-q) for (r,lo,hi,j) in vars_]
    else:
        extra=(F(1) if lam==0 else F(1,lam.denominator)) if is_open else F(0)
        const=F(Kfun(q,n))-n*Lp+lam*n+extra
        coeff=[F(n*(q-j)-q)+lam for (r,lo,hi,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    # group capacities
    byg={}
    for i,(r,lo,hi,j) in enumerate(vars_): byg.setdefault((r,lo,hi),[]).append(i)
    for key,idxs in byg.items():
        add({i:1 for i in idxs}, groups[key])
    # degree caps
    byr={}
    for i,(r,lo,hi,j) in enumerate(vars_): byr.setdefault(r,[]).append(i)
    for r in range(2,q+1):
        if r in byr: add({i:1 for i in byr[r]}, comb(n+r-2,r))
    # Macaulay bands
    pfull={j:p[j-1] for j in range(1,q)}
    for w in range(1,q+1):
        H1=sum(pfull.get(j,0) for j in range(1,min(w,q-1)+1))-1
        for r in range(2,q+1):
            cur=[i for i,(rr,lo,hi,j) in enumerate(vars_) if rr==r and j<=r+w-1]
            if r==2:
                if cur: add({i:2 for i in cur}, (H1+1)*H1)
            else:
                prev=[i for i,(rr,lo,hi,j) in enumerate(vars_) if rr==r-1 and j<=r-1+w-1]
                e={}
                for i in cur: e[i]=e.get(i,0)+r
                for i in prev: e[i]=e.get(i,0)-(H1+r-1)
                add(e,0)
    return dict(const=const,c=coeff,rows=rows,N=N,n=n,p=p,q=q,Lp=Lp,groups=groups,vars=vars_)

def solve_float(model):
    import numpy as np, highspy
    from scipy.sparse import csr_matrix
    rows=model['rows']; N=model['N']; nrow=len(rows)
    if N==0: return float(model['const']), np.zeros(nrow)
    data=[];ri=[];ci=[];ub=np.zeros(nrow)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): ri.append(i); ci.append(k); data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nrow,N)).tocsc()
    c=np.array([float(x) for x in model['c']])
    lp=highspy.HighsLp(); lp.num_col_=N; lp.num_row_=nrow; lp.col_cost_=c
    lp.col_lower_=np.zeros(N); lp.col_upper_=np.full(N,1e30)
    lp.row_lower_=np.full(nrow,-1e30); lp.row_upper_=ub
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_=A.indptr.astype(np.int32)
    lp.a_matrix_.index_=A.indices.astype(np.int32)
    lp.a_matrix_.value_=A.data
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.passModel(lp); h.run()
    try:
        sol=h.getSolution(); val=float(model['const'])+float(h.getObjectiveValue())
        marg=np.array(sol.row_dual)
    except Exception: return None,None
    return val,marg
