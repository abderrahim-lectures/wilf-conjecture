#!/usr/bin/env python3
"""Independent reimplementation of the q=9 linear relaxation model and exact dual check.
Written from the mathematical definitions (no imports from models.py).
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

Q = 9
def _fl(x): return x.numerator // x.denominator
def _ce(x): return -((-x.numerator) // x.denominator)
def _cells():
    bp = sorted(set(F(a,b) for b in range(1,Q) for a in range(b+1)))
    out=[]
    for i in range(len(bp)-1):
        out.append((bp[i],bp[i],False)); out.append((bp[i],bp[i+1],True))
    return out
CELLS = _cells()
def _profiles(n):
    res=[]
    def go(rem, depth, cur):
        if depth==6:
            res.append(tuple(cur+[rem])); return
        for v in range(rem+1): go(rem-v, depth+1, cur+[v])
    for p1 in range(1,n+1): go(n-p1,1,[p1])
    return res

def build(p, lam, mu, is_open):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,Q-1))
    b={}
    b[1]=p[0]-1
    for j in range(2,Q-1): b[j]=p[j-1]
    b={u:v for u,v in b.items() if v>0}
    supp=sorted(b)
    types=[]
    for r in range(2,Q+1):
        for cu in combinations_with_replacement(supp,r):
            cnt={}
            for u in cu: cnt[u]=cnt.get(u,0)+1
            cap=1
            for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
            n1=cnt.get(1,0); S=sum(cu); c1=n1-r+1
            tmin=S+(_fl(F(c1)*lam) if c1>=0 else _fl(F(c1)*mu))
            tmax=S+_ce(F(r)-F(r-1)*lam)-1
            lo=max(r,tmin,2); hi=min(Q,tmax)
            if lo<=hi: types.append((r,tuple(sorted(cnt.items())),cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    extra=(F(1) if lam==0 else F(1,lam.denominator)) if is_open else F(0)
    const=F(n*(n-1)*(Q-1)+comb(n+Q-2,Q-1)-n*n)-n*Lp+lam*n+extra
    cvec=[F(n*(Q-j)-Q)+lam for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    byt={}
    for i,(ti,j) in enumerate(vars_): byt.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in byt: add({i:1 for i in byt[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,Q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    pfull={j:p[j-1] for j in range(1,Q-1)}
    def h1(w): return sum(pfull.get(j,0) for j in range(1,min(w,Q-1)+1))-1
    def hrow(r,w):
        return {i:1 for i,(ti,j) in enumerate(vars_) if types[ti][0]==r and r<=j<=min(Q,r+w-1)}
    for w in range(1,Q+1):
        H1=h1(w)
        for r in range(2,Q+1):
            cur=hrow(r,w)
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=hrow(r-1,w); e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    bv={}
    for i,(ti,j) in enumerate(vars_): bv.setdefault((types[ti][0],j),[]).append(i)
    # L1a
    for r in range(2,Q+1):
        t=2*r
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            d={}
            for i in bv[(r,u)]: d[i]=d.get(i,0)+2
            if t<=Q:
                for l in range(t,min(Q,2*u-2)+1):
                    for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
            if d: add(d,comb(n+t-2,t)+1)
    # L1b
    B2=comb(n,2)
    for u in sorted(b):
        d={}
        for l in range(2,min(Q,2*u-2)+1):
            for i in bv.get((2,l),[]): d[i]=d.get(i,0)+1
        if d: add(d,B2+1-2*b[u])
    # L2
    for u in sorted(b):
        for s in range(1,Q):
            t=1+s
            if t>Q: continue
            Bt=comb(n+t-2,t)
            if s==1:
                for v in sorted(b):
                    d={}
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    if d: add(d,Bt-b[v])
            else:
                for v in range(s,Q+1):
                    if not bv.get((s,v)): continue
                    d={}
                    for i in bv[(s,v)]: d[i]=d.get(i,0)+1
                    for l in range(t,min(Q,u+v-2)+1):
                        for i in bv.get((t,l),[]): d[i]=d.get(i,0)+1
                    if d: add(d,Bt)
    # SC-h r>=2
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            if not bv.get((r,u)): continue
            for k in range(1,Q//r+1):
                for h in range(0,Q+1):
                    s=k*r+h
                    if s>Q: break
                    if h==0 and k<2: continue
                    if not any(k*u+h*jj-k-h+1>Q for jj in sorted(b)): continue
                    d={}
                    for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                    for j in range(s,Q+1):
                        for i in bv.get((s,j),[]): d[i]=d.get(i,0)+1
                    if d: add(d,comb(n+s-2,s))
    # SC-h r=1
    for u in sorted(b):
        for h in range(1,Q+1):
            s=1+h
            if s>Q: break
            if not any(u+h*jj-h>Q for jj in sorted(b)): continue
            d={}
            for j in range(s,Q+1):
                for i in bv.get((s,j),[]): d[i]=d.get(i,0)+1
            if d: add(d,comb(n+s-2,s)-b[u])
    # selfCk r>=2
    for r in range(2,Q+1):
        for u in range(r,Q+1):
            for k in range(2,Q//r+1):
                t=k*r
                if t>Q: break
                d={}
                for i in bv.get((r,u),[]): d[i]=d.get(i,0)+k
                for j in range(t,Q+1):
                    if j<=k*u-k or j>=k*u+k:
                        for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                if d: add(d,comb(n+t-2,t)+(k-1))
    # selfCk r=1
    for u in sorted(b):
        for k in range(2,Q+1):
            d={}
            for j in range(k,Q+1):
                if j<=k*u-k or j>=k*u+k:
                    for i in bv.get((k,j),[]): d[i]=d.get(i,0)+1
            if d: add(d,comb(n+k-2,k)-k*b[u]+(k-1))
    return dict(const=const,c=cvec,rows=rows,N=N)

def verify_dual(model, y_sparse, target=F(-1)):
    N=model['N']; acc={}; dobj=F(0)
    for ri,num,den in y_sparse:
        yi=F(num,den) if isinstance(num,int) else F(num)
        if yi>0: raise AssertionError(('positive dual',ri))
        d,ub=model['rows'][ri]
        dobj+=yi*ub
        for k,a in d.items(): acc[k]=acc.get(k,F(0))+yi*a
    for k in range(N):
        if acc.get(k,F(0))>model['c'][k]:
            raise AssertionError(('infeasible',k,acc.get(k,F(0)),model['c'][k]))
    lb=model['const']+dobj
    if lb<=target: raise AssertionError(('weak',lb,target))
    return lb

if __name__=='__main__':
    # equivalence test against models.py on sample profiles/cells
    import sys, json
    sys.path.insert(0,'research/depth9-all-profiles')
    import models
    tests=[((3,1,0,0,0,0,0),F(2,7),F(2,7),False),((1,1,1,1,1,1,3),F(1,8),F(1,7),True),((5,1,0,0,0,0,0),F(3,8),F(3,8),False)]
    for p,l,m,o in tests:
        A=build(p,l,m,o); B=models.build_linear_model(p,l,m,o)
        assert A['N']==B['N'] and A['const']==B['const'] and A['c']==B['c'] and len(A['rows'])==len(B['rows'])
        for i,(ra,rb) in enumerate(zip(A['rows'],B['rows'])):
            assert ra[0]==rb[0] and ra[1]==rb[1], (i,ra,rb)
    print('INDEPENDENT LINEAR BUILDER MATCHES models.py on samples')
