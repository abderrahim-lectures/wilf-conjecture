import numpy as np
from scipy.optimize import linprog
from math import comb
from itertools import combinations_with_replacement
from fractions import Fraction as F
import sys, time

def ffloor(x): return x.numerator//x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)
def Bn(n,r): return comb(n+r-2,r)
def Kfun(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def cell_list(q):
    bps=sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))
    out=[]
    for i in range(len(bps)-1):
        out.append((bps[i],bps[i],False))
        out.append((bps[i],bps[i+1],True))
    return out

def profiles(n,q,pq_zero=True):
    k=q-1 if not pq_zero else q-2  # p1..p6 if pq_zero (p7=0)
    # sum over k entries =n, p1>=1
    def rec(i,rem,cur):
        if i==k-1:
            cur.append(rem); yield tuple(cur)+(0,)*(q-1-k); cur.pop(); return
        lo=1 if i==0 else 0
        for v in range(lo,rem+1):
            cur.append(v); yield from rec(i+1,rem-v,cur); cur.pop()
    yield from rec(0,n,[])

def build_model(q,n,p,lam,mu,is_open,use_scale=True,use_C=False,use_scaleQ=False):
    # p length q-1 with last entry zero if pq_zero
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    b={u:(p[u-1]-1 if u==1 else p[u-1]) for u in range(1,q)}
    supp=[u for u in range(1,q) if b[u]>0]
    types=[]
    for r in range(2,q+1):
        for cu in combinations_with_replacement(supp,r):
            cnt={}
            for u in cu: cnt[u]=cnt.get(u,0)+1
            cap=1
            for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
            n1=cnt.get(1,0); S=sum(cu); c1=n1+1-r
            if c1>=0: tmin=S+ffloor(F(c1)*lam)
            else: tmin=S+ffloor(F(c1)*mu)
            tmax=S+fceil(F(r)-F(r-1)*lam)-1
            lo=max(r,tmin,2); hi=min(q,tmax)
            if lo<=hi:
                types.append((r,tuple(sorted(cnt.items())),cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    extra=F(1) if (is_open and lam==0) else (F(1,lam.denominator) if is_open else F(0))
    const=F(Kfun(q,n))-F(n)*Lp + lam*n + extra
    coeff=[F(n*(q-j)-q)+lam for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    bytype={}
    for i,(ti,j) in enumerate(vars_): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype: add({i:1 for i in bytype[ti]}, T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,q+1):
        if r in byr: add({i:1 for i in byr[r]}, comb(n+r-2,r))
    # Macaulay
    def hdict(r,w):
        return {i:1 for i,(ti,j) in enumerate(vars_) if types[ti][0]==r and r<=j<=min(q,r+w-1)}
    def h1(w):
        return sum(b.get(j,0) for j in range(1,min(w,q-1)+1))
    Hcache={(r,w):hdict(r,w) for w in range(1,q) for r in range(2,q+1)}
    for w in range(1,q):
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
    # beta aggregate index
    bv={}
    for r in range(2,q+1):
        for j in range(r,q+1):
            bv[(r,j)]=[i for i,(ti,jj) in enumerate(vars_) if types[ti][0]==r and jj==j]
    pairs=[(r,j) for r in range(2,q+1) for j in range(r,q+1) if bv[(r,j)]]
    P=len(pairs); pid={pr:k for k,pr in enumerate(pairs)}
    TOT=N
    if use_scale:
        # add scaling rows beta_{u,r}+T_{kr} <= B_{kr}
        for r in range(2,q+1):
            for u in range(r,q+1):
                if not bv.get((r,u)): continue
                for k in range(2,q//r+1):
                    if k*(u-1)+1>q:
                        d={}
                        for i in bv.get((r,u),[]): d[i]=d.get(i,0)+1
                        for j in range(k*r,q+1):
                            for i in bv.get((k*r,j),[]): d[i]=d.get(i,0)+1
                        add(d,Bn(n,k*r))
    if use_scale and use_scaleQ:
        # generalized scaling with fixed multiset Q = h copies of one primitive in level jj
        # beta_{u,r} + T_{k r + h} <= B(n, k r + h)  whenever b[jj]>0 and
        # k*u + h*jj - k - h + 1 > q.
        for jj in range(1,q):
            if b.get(jj,0)<=0: continue
            for r in range(2,q+1):
                for u in range(r,q+1):
                    if not bv.get((r,u)): continue
                    for k in range(1,q//r+1):
                        for h in range(1,q+1):
                            s_deg=k*r+h
                            if s_deg>q: break
                            if k*u + h*jj - k - h + 1 > q:
                                d={}
                                for i in bv.get((r,u),[]): d[i]=d.get(i,0)+1
                                for jj2 in range(s_deg,q+1):
                                    for i in bv.get((s_deg,jj2),[]): d[i]=d.get(i,0)+1
                                add(d,Bn(n,s_deg))
    if use_C:
        # extend variables by z_{r,j} for pairs in pairs; recompute rows already use indices <N
        # We'll map z index = N + pid
        # First add beta_{r,j} <= B_r z_{r,j}, z<=1
        for (r,j) in pairs:
            d={i:1 for i in bv[(r,j)]}
            d[N+pid[(r,j)]]=-F(Bn(n,r))
            add(d,0)
        for k in range(P):
            add({N+k:1},1)
        Mbig=F(sum(Bn(n,r) for r in range(2,q+1))+sum(b.values())+10)
        strata=[]
        for j in range(1,q):
            if b[j]>0: strata.append((j,1,None,b[j]))
        for (r,j) in pairs:
            strata.append((j,r,pid[(r,j)],None))
        for ia,(u,r,pia,fixa) in enumerate(strata):
            for ib in range(ia,len(strata)):
                v,s_,pib,fixb=strata[ib]
                t=r+s_
                Bt=F(Bn(n,t)) if t>=0 else F(0)
                d={}
                if t<=q:
                    for l in range(t,min(q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                if r>=2:
                    for i in bv.get((r,u),[]): d[i]=d.get(i,0)+1
                if s_>=2:
                    for i in bv.get((s_,v),[]): d[i]=d.get(i,0)+1
                cb=F(fixa if r==1 else 0)+F(fixb if s_==1 else 0)
                nz=0
                if r>=2:
                    d[N+pia]=d.get(N+pia,0)+Mbig; nz+=1
                if s_>=2:
                    d[N+pib]=d.get(N+pib,0)+Mbig; nz+=1
                add(d,Bt+1-cb+nz*Mbig)
        TOT=N+P
        coeff=coeff+[F(0)]*P
    return dict(const=float(const),const_exact=const,c=np.array([float(x) for x in coeff]),c_exact=coeff,rows=rows,N=N,TOT=TOT,
                vars=vars_,types=types,b=b,pairs=pairs,bv=bv,n=n,p=p,lam=lam,mu=mu,is_open=is_open)

def solve(model):
    N=model['TOT']
    if N==0:
        class R: pass
        r=R(); r.success=True; r.fun=0.0; r.x=[]; r.message='empty'; return r
    A=np.zeros((len(model['rows']),N)); ub=np.zeros(len(model['rows']))
    for i,(d,u) in enumerate(model['rows']):
        for k,v in d.items(): A[i,k]=float(v)
        ub[i]=float(u)
    res=linprog(model['c'],A_ub=A,b_ub=ub,bounds=[(0,None)]*N,method='highs')
    return res

if __name__=='__main__':
    q=8; n=int(sys.argv[1]) if len(sys.argv)>1 else 3
    mode=sys.argv[2] if len(sys.argv)>2 else 'scale'
    t0=time.time(); worst=None; neg=0; tot=0; fails=0
    for p in profiles(n,q,pq_zero=True):
        for lam,mu,op in cell_list(q):
            m=build_model(q,n,p,lam,mu,op,use_scale=('scale' in mode),use_C=('C' in mode),use_scaleQ=('scaleQ' in mode))
            res=solve(m)
            if not res.success:
                fails+=1; print('FAIL',p,lam,mu,op,res.message); continue
            val=m['const']+res.fun
            tot+=1
            if val < -1e-6:
                neg+=1
                if worst is None or val<worst[0]:
                    worst=(val,p,str(lam),str(mu),op)
    print(f'q={q} n={n} mode={mode} cases={tot} neg={neg} fails={fails} worst={worst} time={time.time()-t0:.2f}s')
