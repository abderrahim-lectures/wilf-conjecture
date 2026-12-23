#!/usr/bin/env python3
"""Exact type-window relaxation for W0-rho per profile, cell or cell-free."""
from fractions import Fraction as F
from math import comb

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)

def bps(q):
    return sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))

def cells(q):
    B=bps(q); out=[]
    for i in range(len(B)-1):
        a,b=B[i],B[i+1]
        out.append((a,a,False)); out.append((a,b,True))
    return out

def profile_cache(p,q):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    b={1:p[0]-1}
    for j in range(2,q):
        b[j]=p[j-1]
    b={j:v for j,v in b.items() if v>0}
    supports=sorted(b)
    cand=[]
    for r in range(2,q+1):
        Smax=q+r-1
        def rec(idx,rem,S,cnt):
            if rem==0:
                c1=cnt.get(1,0)+1-r
                cap=1
                for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
                cand.append((r,tuple(sorted(cnt.items())),cap,S,c1))
                return
            if idx>=len(supports): return
            if S+rem*supports[idx]>Smax: return
            u=supports[idx]
            nxt=supports[idx+1] if idx+1<len(supports) else 1
            for k in range(rem+1):
                if k>0: cnt[u]=cnt.get(u,0)+k
                S2=S+u*k
                if S2+(rem-k)*nxt<=Smax:
                    rec(idx+1,rem-k,S2,cnt)
                if k>0:
                    if cnt[u]==k: del cnt[u]
                    else: cnt[u]-=k
        rec(0,r,0,{})
    return dict(n=n,Lp=Lp,b=b,cand=cand,q=q,p=tuple(p))

def model(p,q,lam=None,mu=None,is_open=False,cellfree=False,cache=None):
    """If cellfree, lam/mu ignored and lambda-free windows used."""
    if cache is None: cache=profile_cache(p,q)
    n=cache['n']; Lp=cache['Lp']; cand=cache['cand']
    types=[]
    for (r,cntt,cap,S,c1) in cand:
        if cellfree:
            tmin=S+min(0,c1)
            tmax=S+r-1
        else:
            fl_lam=ffloor(F(c1)*lam) if c1>=0 else None
            tmin=S+(fl_lam if c1>=0 else ffloor(F(c1)*mu))
            tmax=S+fceil(F(r)-F(r-1)*lam)-1
        lo=max(r,tmin,2); hi=min(q,tmax)
        if lo<=hi: types.append((r,cntt,cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    const=F(n*(n-1)*(q-1)-n*Lp)
    coeff=[F(n*(q-j)-q) for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:v for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    bytype={}
    for i,(ti,j) in enumerate(vars_): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype: add({i:1 for i in bytype[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    pfull={j:p[j-1] for j in range(1,q)}
    def h1(w): return sum(pfull.get(j,0) for j in range(1,min(w,q-1)+1))-1
    Hcache={(r,w):{} for w in range(1,q+1) for r in range(2,q+1)}
    for i,(ti,j) in enumerate(vars_):
        r=types[ti][0]
        for w in range(max(1,j-r+1),q+1): Hcache[(r,w)][i]=1
    for w in range(1,q+1):
        H1=h1(w)
        for r in range(2,q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    return dict(const=const,c=coeff,rows=rows,N=N,n=n,p=tuple(p),Lp=Lp,q=q,types=types,vars=vars_)

def solve_float(m):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    rows=m['rows']; N=m['N']; nr=len(rows)
    if N==0: return float(m['const']), []
    data=[];ri=[];ci=[];ub=np.zeros(nr)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items():
            ri.append(i);ci.append(k);data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nr,N)).tocsc()
    c=np.array([float(x) for x in m['c']])
    res=linprog(c,A_ub=A,b_ub=ub,bounds=[(0,None)]*N,method='highs')
    if not res.success: return None,None
    return float(m['const'])+res.fun, res.ineqlin.marginals if hasattr(res,'ineqlin') else None

def cellfree_value(p,q):
    m=model(p,q,cellfree=True)
    val,marg=solve_float(m)
    return val,m

def cell_min_value(p,q,verbose=False):
    cache=profile_cache(p,q)
    best=None; bestcell=None; vals=[]
    for (lam,mu,openf) in cells(q):
        m=model(p,q,lam,mu,openf,cache=cache)
        val,_=solve_float(m)
        if val is None: continue
        vals.append((val,lam,mu,openf,len(m['vars'])))
        if best is None or val<best:
            best=val; bestcell=(lam,mu,openf)
    return best,bestcell,vals

if __name__=='__main__':
    tests=[((1,0,0,0,2,0,0,0,0),10),
           ((1,0,0,3,0,0,0,0,0),10),
           ((1,0,0,0,0,0,0,0,0),10),
           ((1,0,0,0,0,0,0,0,1),10),
           ((2,0,0,0,0,0,0,0,1),10)]
    for p,q in tests:
        v,m=cellfree_value(p,q)
        bc,bcell,vals=cell_min_value(p,q)
        print(p,'q=',q,'n=',sum(p),'Lp=',sum((j-1)*p[j-1] for j in range(1,q)),'cellfree=',v,'cellmin=',bc,'at',bcell,'#vars',m['N'])
