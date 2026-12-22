#!/usr/bin/env python3
"""Exact check of the scaling/multiplication inequality on Kunz semigroups.

Scaling inequality (valid for every numerical semigroup, every 2<=r, k>=1?):
  if k>=2, kr<=q and k(u-1)+1>q, then beta_{u,r} + T_{kr} <= B(n,kr),
where T_s = sum_j beta_{j,s}, B(n,s)=C(n+s-2,s), beta_{j,r} counts elements
of X_j (X_q\\P for j=q) that are exact r-sums of B=P cap L minus {m}.
"""
import itertools, sys
from math import comb

def stats_from_kunz(m, ks):
    # ks list length m-1, positive ints, Kunz axioms
    for i in range(1,m):
        for j in range(i,m):
            s=i+j
            if s<m:
                if ks[i-1]+ks[j-1] < ks[s-1]: return None
            elif s>m:
                if ks[i-1]+ks[j-1]+1 < ks[s-m-1]: return None
    # Apéry w_i = k_i*m+i
    X=[0]+[ks[i-1]*m+i for i in range(1,m)]
    F=max(X)-m
    c=F+1
    q=(c+m-1)//m
    rho=q*m-c
    # primitives: m plus Apéry not sum of two nonzero Apéry
    Xs=set(X)
    Xpos=[x for x in X if x>0]
    sums2={a+b for a in Xpos for b in Xpos}
    P=[m]+[x for x in Xpos if x not in sums2]
    Pset=set(P)
    B=[p for p in P if p!=m and p<c]
    n=len(P)- (1 if m in Pset else 0) # P cap L? includes m and B; top primitives >=c excluded
    # actually n=|P cap [0,c)| = 1+|B| since m<c? m<c for q>=2; handle q=1 separately
    n=sum(1 for p in P if p<c)
    # levels
    def lev(x): return (x+rho)//m
    beta={}
    for x in Xpos:
        if x in Pset:
            continue # primitive, exact length 1
        # find minimal r such that x is sum of r elements of B
        # BFS over sums up to x
        reach={0:0}
        frontier={0:0}
        # simple DP over sums using B
        # minimal number of B summands
        dp={0:0}
        # unbounded coin change min coins
        for s in range(1,x+1):
            best=None
            for b in B:
                if b<=s and (s-b) in dp:
                    v=dp[s-b]+1
                    if best is None or v<best: best=v
            if best is not None: dp[s]=best
        r=dp.get(x)
        if r is None:
            return ('error',m,ks,x,B)
        if r>=2:
            j=lev(x)
            # x in X_q\P counts too (it's in Xpos and not P)
            beta[(j,r)]=beta.get((j,r),0)+1
    return dict(m=m,q=q,rho=rho,c=c,n=n,X=X,P=P,B=B,beta=beta)

def check_scaling(st):
    m,q,n,beta=st['m'],st['q'],st['n'],st['beta']
    if q<4 or n<2: return None
    def Bfun(r): return comb(n+r-2,r)
    T={}
    for (j,r),v in beta.items():
        T[r]=T.get(r,0)+v
    bad=[]
    for r in range(2,q+1):
        if r not in T: continue
        for u in range(r,q+1):
            bu=beta.get((u,r),0)
            if bu==0: continue
            for k in range(2,q//r+1):
                if k*(u-1)+1>q:
                    lhs=bu+T.get(k*r,0)
                    if lhs>Bfun(k*r):
                        bad.append((r,u,k,bu,T.get(k*r,0),Bfun(k*r)))
    return bad

def run(m,K=5):
    cnt=0; badcnt=0; maxq=0
    for ks in itertools.product(range(1,K+1), repeat=m-1):
        st=stats_from_kunz(m,ks)
        if st is None: continue
        if isinstance(st,tuple) and st and st[0]=='error':
            print('ERROR',st); continue
        cnt+=1; maxq=max(maxq,st['q'])
        bad=check_scaling(st)
        if bad:
            badcnt+=1
            print('BAD',m,ks,st['q'],st['n'],bad)
            if badcnt>10: return
    print(f'm={m} K={K} semigroups={cnt} maxq={maxq} scaling_violations={badcnt}')

if __name__=='__main__':
    for m,K in [(2,12),(3,11),(4,10),(5,10),(6,9),(7,8),(8,5)]:
        run(m,K)
