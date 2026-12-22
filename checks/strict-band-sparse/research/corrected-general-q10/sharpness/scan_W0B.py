from fractions import Fraction as F
from math import comb
import numpy as np, sys, time
from scipy.optimize import linprog
import strong_scan as ss
from strong_scan import Q, profiles, cells, build, Kfun

def build_W0B(p,lam,mu,is_open):
    # base model for G=W0-Phi, then add (Phi-B)
    n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,Q-1))
    # replicate build but objective G = K-nLp+lambda*n+extra + sum(n(Q-j)-Q+lambda)x
    b={1:p[0]-1}
    for j in range(2,Q-1): b[j]=p[j-1]
    b={j:v for j,v in b.items() if v>0}
    supports=sorted(b)
    from itertools import combinations_with_replacement
    fl_lam={c:ss.ffloor(F(c)*lam) for c in range(-Q,Q+1)}
    fl_mu={c:ss.ffloor(F(c)*mu) for c in range(-Q,Q+1)}
    tmax_add={r:ss.fceil(F(r)-F(r-1)*lam)-1 for r in range(2,Q+1)}
    types=[]
    for r in range(2,Q+1):
        for cu in combinations_with_replacement(supports,r):
            cnt={}
            for u in cu: cnt[u]=cnt.get(u,0)+1
            cap=1
            for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
            n1=cnt.get(1,0); S=sum(cu); c1=n1+1-r
            tmin=S+(fl_lam[c1] if c1>=0 else fl_mu[c1]); tmax=S+tmax_add[r]
            lo=max(r,tmin,2); hi=min(Q,tmax)
            if lo<=hi: types.append((r,tuple(sorted(cnt.items())),cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    extra=(F(1) if lam==0 else F(1,lam.denominator)) if is_open else F(0)
    B=min((Q-k)*(n*n-comb(n+k-1,k)) for k in range(1,Q+1))
    Phi=n*n-comb(n+Q-2,Q-1)
    const=F(Kfun(n))-F(n*Lp)+lam*n+extra+(Phi-B)
    coeff=[F(n*(Q-j)-Q)+lam for (ti,j) in vars_]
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
        for w in range(max(1,j-r+1),Q+1): Hcache[(r,w)][i]=1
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
    return dict(const=float(const), c=np.array([float(x) for x in coeff]), rows=rows, bs=bs, N=N)

def solve(m):
    if m['N']==0: return m['const']
    A=np.zeros((len(m['rows']),m['N']))
    for ri,d in enumerate(m['rows']):
        for i,v in d.items(): A[ri,i]=v
    res=linprog(m['c'],A_ub=A,b_ub=np.array(m['bs']),bounds=[(0,None)]*m['N'],method='highs')
    assert res.success,res.message
    return m['const']+res.fun

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 3
    cells_=cells(); best=None; neg=0; cnt=0; t0=time.time()
    for p in profiles(n):
        for lam,mu,op in cells_:
            m=build_W0B(p,lam,mu,op); v=solve(m); cnt+=1
            if v<1e-7: neg+=1
            if best is None or v<best[0]: best=(v,p,str(lam),str(mu),op)
    print(f"q=10 n={n} cases={cnt} min_lb_W0-B={best[0]:.6f} arg={best[1:]} neg(<=0)={neg} time={time.time()-t0:.1f}")
