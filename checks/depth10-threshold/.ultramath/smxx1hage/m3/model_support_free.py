#!/usr/bin/env python3
"""Independent exact cell-free LP model for support-{1,2} profiles.

Written from results/corrected-q1112.md sections 2--3 and the free-window
lemma.  All coefficients and bounds are Python integers.
"""
from math import comb

def Kfun(q,n):
    return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def Phi(q,n):
    return n*n-comb(n+q-2,q-1)

def Bfun(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def support_profile(q,p1,p2):
    """p=(p1,p2,0,...,0) of length q-2 (levels 1..q-2); p1>=1,p2>=1."""
    assert q>=4 and p1>=1 and p2>=1 and p1+p2>=2
    return tuple([p1,p2]+[0]*max(0,q-4))

def build_free_support(q,p1,p2):
    p=support_profile(q,p1,p2)
    assert len(p)==q-2
    n=p1+p2
    Lp=p2  # sum (j-1)p_j = 1*p2
    a=p1-1; b=p2
    types=[]  # (r,cnt,n1,n2,cap,S,c1,lo,hi)
    for r in range(2,q+1):
        # all splits n1+n2=r (multisets may repeat the same primitive)
        for n1 in range(0,r+1):
            n2=r-n1
            if a==0 and n1>0: continue
            if b==0 and n2>0: continue
            cap=comb(a+n1-1,n1) if n1>0 else 1
            if n2>0: cap*=comb(b+n2-1,n2)
            S=n1+2*n2
            if S>q+r-1: continue
            c1=n1+1-r  # =1-n2
            lo=max(r,S+min(0,c1),2)
            hi=min(q,S+r-1)
            if lo<=hi:
                types.append((r,(n1,n2),n1,n2,cap,S,c1,lo,hi))
    vars_ext=[]
    for ti,T in enumerate(types):
        lo,hi=T[7],T[8]
        for j in range(lo,hi+1):
            vars_ext.append((ti,j))
    rows=[]
    def add(d,ub,label):
        dd={i:v for i,v in d.items() if v!=0}
        if dd: rows.append((dd,ub,label))
    # 1 type capacities
    bytype={}
    for i,(ti,j) in enumerate(vars_ext): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype:
            add({i:1 for i in bytype[ti]},T[4],('typecap',ti))
    # 2 degree caps
    byr={}
    for i,(ti,j) in enumerate(vars_ext): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,q+1):
        if r in byr:
            add({i:1 for i in byr[r]},comb(n+r-2,r),('degree',r))
    # 3 condensed Macaulay bands
    # Hcache[(r,w)] = vars (ti,j) with r=types[ti][0] and r<=j<=min(q,r+w-1)
    Hcache={(r,w):{} for w in range(1,q+1) for r in range(2,q+1)}
    for i,(ti,j) in enumerate(vars_ext):
        r=types[ti][0]
        for w in range(max(1,j-r+1),q+1):
            Hcache[(r,w)][i]=1
    pfull={1:p1,2:p2}
    def h1(w):
        return sum(pfull.get(j,0) for j in range(1,min(w,q-1)+1))-1
    for w in range(1,q+1):
        H1=h1(w)
        for r in range(2,q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur:
                    add({i:2*v for i,v in cur.items()},(H1+1)*H1,('band2',w))
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0,('band',w,r))
    const=Kfun(q,n)-n*Lp
    coeff=[n*(q-j)-q for (ti,j) in vars_ext]
    return dict(const=const,c=coeff,rows=rows,N=len(vars_ext),n=n,p=p,Lp=Lp,q=q,
                types=types,vars=vars_ext)

def formula_lbB(q,n,p1):
    """Conjectured exact cell-free lb for W0-B_q(n) on support {1,2}."""
    T=p1*(p1+1)//2
    if n<q: return n*(T-n)
    assert n==q
    return -q*(q-p1)

def primal_xstar(m,q,n):
    """Formula assignment from prior exact certificate package."""
    x={}
    for i,(ti,j) in enumerate(m['vars']):
        T=m['types'][ti]
        r,cnt,n1,n2,cap=T[0],T[1],T[2],T[3],T[4]
        val=0
        if n<q:
            if r==2:
                jstar=3 if n2==0 else 4
                if j==jstar: val=cap
            elif 3<=r<=q-2:
                if j==r+2: val=cap
        else:
            if 2<=r<=q-1:
                if j==r+1: val=cap
        if val: x[i]=val
    return x

def check_primal(m,x):
    assert all(isinstance(v,int) and v>=0 for v in x.values())
    for ri,(d,ub,lab) in enumerate(m['rows']):
        lhs=sum(v*x.get(k,0) for k,v in d.items())
        assert lhs<=ub,('primal infeasible',ri,lab,lhs,ub)
    return m['const']+sum(m['c'][k]*v for k,v in x.items())
