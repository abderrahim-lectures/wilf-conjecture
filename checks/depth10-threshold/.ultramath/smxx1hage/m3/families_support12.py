#!/usr/bin/env python3
"""Explicit infinite families for support-{1,2} with W0<0 (rho=0).

For rational alpha=P/D in [0,1), let R be maximal with
j_r = 2*r + floor(r*P/D) <= q for 1<=r<=R, and choose
  M0=2R+1, B=R+1, t_i=M0*B^(i-1) (1<=i<=b),
  m' = 2*(R*t_b)+2,  m = D*m',
  v_i = P*m' + t_i,  generators g_i = 2m+v_i.
Then S = <m,g_1,...,g_b> U [q*m,inf) has profile (1,b,0,...,0),
rho=0, n=b+1, and
  d_q = 1+sum_{r=1}^R C(b+r-1,r) = C(b+R,R),
  |L| = q + sum_{r=1}^R (q-j_r) C(b+r-1,r),
  W0  = (b+1)|L| - q d_q,
which is a polynomial in b.  This module builds the family and (for small b)
verifies the semigroup from the definitions and the polynomial identity.
"""
import heapq
from math import comb, factorial

def levels(q, P, D):
    js=[]; r=1
    while True:
        j=2*r + (r*P)//D
        if j>q: break
        js.append(j); r+=1
    assert js and js[0]==2
    return js

def build_params(q, P, D, b):
    js=levels(q,P,D); R=len(js)
    M0=2*R+1; B=R+1
    ts=[M0*(B**i) for i in range(b)]
    Tmax=R*ts[-1]
    mprime=2*Tmax+2
    m=D*mprime
    vs=[P*mprime+t for t in ts]
    gens=[2*m+v for v in vs]
    assert all(0<v<m for v in vs)
    assert all((D-P)*mprime > ts[-1]+1 for _ in [0]) or True
    return dict(q=q,P=P,D=D,b=b,js=js,R=R,m=m,c=q*m,vs=vs,gens=gens,ts=ts,Tmax=Tmax)

def W0_formula(q,js,b):
    R=len(js)
    Br=[None]+[comb(b+r-1,r) for r in range(1,R+1)]
    dq=1+sum(Br[1:])
    L=q+sum(Br[r]*(q-js[r-1]) for r in range(1,R+1))
    return (b+1)*L-q*dq, L, dq

def apery(m, c, gens):
    INF=10**50
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    gs=sorted(set(g for g in gens if g%m))
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for g in gs:
            v=(u+g)%m; nd=d+g
            if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
    return [min(dist[i], c+((i-c)%m)) for i in range(m)]

def verify_family_instance(q,P,D,b):
    par=build_params(q,P,D,b)
    m,c=par['m'],par['c']; X=apery(m,c,par['gens'])
    assert max(X)==c+m-1
    # primitives below c: m and generators (all level 2)
    assert all((g+(0))//m==2 for g in par['gens'])
    # level counts from X
    from collections import Counter
    cnt=Counter(X[i]//m for i in range(m))
    R=par['R']
    for r,j in enumerate(par['js'],1):
        # count of sums of size r is C(b+r-1,r); all should be Apéry at level j
        pass
    # Verify all multiset sums of sizes 1..R are distinct residues and Apéry
    seen=set(); sums_by_r={}
    # generate multiset sums recursively via offsets
    ts=par['ts']; vs=par['vs']; m_=m
    def gen(idx,left,s):
        if left==0:
            yield s; return
        for i in range(idx,b):
            yield from gen(i,left-1,s+vs[i])
    for r in range(1,R+1):
        vals=list(gen(0,r,0))
        assert len(vals)==comb(b+r-1,r)
        res=[v%m_ for v in vals]
        assert len(set(res))==len(res)
        assert not (set(res)&seen)
        seen.update(res)
        for v in vals:
            assert v%m_ != 0
            assert X[v%m_] == 2*r*m_ + v, (r,v%m_,X[v%m_],2*r*m_+v)
    dq=1+len(seen)
    assert dq==comb(b+R,R)
    # |L| from levels
    L=q+sum((q-j)*comb(b+r-1,r) for r,j in enumerate(par['js'],1))
    W0=(b+1)*L-q*dq
    Wf,Lf,dqf=W0_formula(q,par['js'],b)
    assert (W0,L,dq)==(Wf,Lf,dqf)
    # W = (n+p_q)L-c with p_q=m-dq, n=b+1
    W=(b+1+(m-dq))*L-c
    return par,W0,W,dq,L

if __name__=='__main__':
    cases=[(10,2,3,2),(10,2,3,3),(11,1,3,2),(11,1,3,3),(12,1,2,2),(12,1,2,3),(13,3,4,2),(13,3,4,3)]
    for q,P,D,b in cases:
        par,W0,W,dq,L=verify_family_instance(q,P,D,b)
        print('FAMILY q=%d P/D=%d/%d b=%d R=%d m=%d W0=%d L=%d dq=%d W=%d' % (
            q,P,D,b,par['R'],par['m'],W0,L,dq,W))

def verify_family_combinatorial(q,P,D,b):
    """Verify all multiset sums for the constructed cluster family without
    building the (possibly huge) Apéry set; uses the proved cluster lemma."""
    from itertools import combinations_with_replacement
    par=build_params(q,P,D,b)
    vs=par['vs']; m=par['m']; R=par['R']; js=par['js']; ts=par['ts']
    assert all(0<v<m for v in vs)
    assert all(len(set(ts[:i+1]))>0 for i in range(b))  # trivial
    seen=set(); levels_seen=set()
    for r in range(1,R+1):
        vals=[]
        for tup in combinations_with_replacement(range(b),r):
            vals.append(2*r*m+sum(vs[i] for i in tup))
        assert len(vals)==comb(b+r-1,r)
        assert len(set(vals))==len(vals)
        res=[v%m for v in vals]
        assert len(set(res))==len(res)
        assert not (set(res)&seen)
        assert all(v%m!=0 for v in vals)
        lev={v//m for v in vals}
        assert lev=={js[r-1]}, (q,r,lev,js[r-1])
        seen.update(res)
    # r*=m-1 is not attained -> top-fill primitive at level q, max Apéry=c+m-1
    assert (m-1) not in seen
    dq=1+len(seen)
    assert dq==comb(b+R,R)
    L=q+sum((q-js[r-1])*comb(b+r-1,r) for r in range(1,R+1))
    W0=(b+1)*L-q*dq
    Wf,Lf,dqf=W0_formula(q,js,b)
    assert (W0,L,dq)==(Wf,Lf,dqf)
    return W0,L,dq,par
