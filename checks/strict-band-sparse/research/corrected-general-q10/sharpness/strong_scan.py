#!/usr/bin/env python3
"""Float LP scan for strong gap S_Q = W0-rho-Phi_Q(n) at Q=10 using base relaxation."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
import numpy as np, sys, time
from scipy.optimize import linprog

Q=10
BPS=sorted(set(F(a,b) for b in range(1,Q) for a in range(b+1)))
def ffloor(x): return x.numerator//x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)
def cells():
    out=[]
    for i in range(len(BPS)-1):
        a,b=BPS[i],BPS[i+1]
        out.append((a,a,False))
        out.append((a,b,True))
    return out
def profiles(n):
    # p1..p_{Q-2}, p1>=1, sum n
    k=Q-2
    def rec(i,rem):
        if i==k: yield (rem,); return
        for v in range(rem+1):
            for tail in rec(i+1,rem-v): yield (v,)+tail
    for p1 in range(1,n+1):
        for rest in rec(2,n-p1): yield (p1,)+rest

def Kfun(n): return n*(n-1)*(Q-1)+comb(n+Q-2,Q-1)-n*n

def build(p,lam,mu,is_open):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,Q-1))
    b={1:p[0]-1}
    for j in range(2,Q-1): b[j]=p[j-1]
    b={j:v for j,v in b.items() if v>0}
    supports=sorted(b)
    fl_lam={c:ffloor(F(c)*lam) for c in range(-Q,Q+1)}
    fl_mu={c:ffloor(F(c)*mu) for c in range(-Q,Q+1)}
    tmax_add={r:fceil(F(r)-F(r-1)*lam)-1 for r in range(2,Q+1)}
    types=[]
    for r in range(2,Q+1):
        for cu in combinations_with_replacement(supports,r):
            cnt={}
            for u in cu: cnt[u]=cnt.get(u,0)+1
            cap=1
            for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
            n1=cnt.get(1,0); S=sum(cu); c1=n1+1-r
            tmin=S+(fl_lam[c1] if c1>=0 else fl_mu[c1])
            tmax=S+tmax_add[r]
            lo=max(r,tmin,2); hi=min(Q,tmax)
            if lo<=hi: types.append((r,tuple(sorted(cnt.items())),cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    const=F(Kfun(n))-F(n*Lp)
    coeff=[F(n*(Q-j)-Q) for (ti,j) in vars_]
    rows=[]; bs=[]
    def add(d,ub):
        dd={i:v for i,v in d.items() if v!=0}
        if dd: rows.append(dd); bs.append(float(ub))
    bytype={}
    for i,(ti,j) in enumerate(vars_): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype: add({i:1 for i in bytype[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,Q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    pfull={j:p[j-1] for j in range(1,Q-1)}
    def h1(w): return sum(pfull.get(j,0) for j in range(1,min(w,Q-1)+1))-1
    Hcache={(r,w):{} for w in range(1,Q+1) for r in range(2,Q+1)}
    for i,(ti,j) in enumerate(vars_):
        r=types[ti][0]
        for w in range(max(1,j-r+1),Q+1):
            Hcache[(r,w)][i]=1
    for w in range(1,Q+1):
        H1=h1(w)
        for r in range(2,Q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    return dict(const=float(const), c=np.array([float(x) for x in coeff]), rows=rows, bs=bs, N=N, types=types, vars=vars_, n=n, p=p, lam=lam, mu=mu, is_open=is_open, Lp=Lp, b=b)

def solve_model(m):
    if m['N']==0:
        return m['const'], None
    A=None; b=None
    if m['rows']:
        A=np.zeros((len(m['rows']),m['N']))
        for ri,d in enumerate(m['rows']):
            for i,v in d.items(): A[ri,i]=v
        b=np.array(m['bs'])
    res=linprog(m['c'],A_ub=A,b_ub=b,bounds=[(0,None)]*m['N'],method='highs')
    if not res.success:
        return None,res
    return m['const']+res.fun, res.x

def main():
    n=int(sys.argv[1]) if len(sys.argv)>1 else 3
    mode=sys.argv[2] if len(sys.argv)>2 else 'strong'
    cells_=cells()
    print(f"Q={Q} n={n} mode={mode} profiles={sum(1 for _ in profiles(n))} cells={len(cells_)}")
    best=None; worst=[]; cnt=0; neg=0
    t0=time.time()
    for p in profiles(n):
        for lam,mu,op in cells_:
            m=build(p,lam,mu,op)
            val,x=solve_model(m)
            cnt+=1
            if val is None:
                print("LP FAIL",p,lam,mu,op); return
            if val<-1e-7: neg+=1
            if best is None or val<best[0]:
                best=(val,p,lam,mu,op,m['N'])
            if val< -1e-7 and len(worst)<20:
                worst.append((val,p,str(lam),str(mu),op,m['N']))
        # progress
        if cnt%500==0: print("...",cnt,"best",best[0],"time",round(time.time()-t0,1),flush=True)
    print("DONE cnt",cnt,"neg_cells",neg,"best",best,"time",round(time.time()-t0,1))
    for w in worst[:10]: print("WORST",w)
if __name__=='__main__': main()
