#!/usr/bin/env python3
"""General-q general-profile family:
q>=4, n>=3, D=q^(n-3), E={0} u {q^i:0<=i<=n-3}, e0=(q-1)D+1,
m=q e0, rho=m-e0=(q-1)e0, c=q m-rho=(q-1)m+e0, a=m+e0, B=a+E,
S=<{m} u B> u [c,inf).
Then q(S)=q, profile (1,n-1,0,...,0), beta_{r+1,r}=B_r=C(n+r-2,r) for 2<=r<=q-1,
W0-rho-Phi_q(n) = -n(n-1), W0-Phi_q(n)=rho-n(n-1)>0.
Exact integer verification for small (q,n)."""
from math import comb
from fractions import Fraction

def Phi(q,n):
    return -comb(n,3) - sum(comb(n+r-2,r) for r in range(4,q))

def verify(q,n,verbose=True):
    D = q**(n-3)
    E = [0] + [q**i for i in range(n-2)]
    assert len(E)==n-1 and max(E)==D
    e0 = (q-1)*D + 1
    m = q*e0
    rho = m - e0
    c = q*m - rho
    a = m + e0
    B = [a+e for e in E]
    lim = c + m
    reach = bytearray(lim)
    reach[0]=1
    gens=[m]+B
    for x in range(lim):
        if reach[x]:
            for g in gens:
                if x+g < lim: reach[x+g]=1
    def inS(x):
        if x<0: return False
        if x>=c: return True
        return bool(reach[x])
    assert not inS(c-1)
    # Apéry
    X=[]
    for r in range(m):
        w=None
        for x in range(r,c+m,m):
            if inS(x): w=x; break
        assert w is not None
        X.append(w)
    assert len(set(X))==m
    # levels
    level=lambda s:(s+rho)//m
    # P via Apéry sums
    Xp=[w for w in X if w!=0]
    sums=set()
    for x in Xp:
        for y in Xp: sums.add(x+y)
    P=sorted([m]+[w for w in Xp if w not in sums])
    Pset=set(P)
    L=[x for x in range(c) if inS(x)]
    nL=len(L)
    p=[0]*(q+1)
    for g in P:
        if g<c: p[level(g)]+=1
    pq=sum(1 for g in P if g>=c)
    nc=sum(1 for g in P if g<c)
    alpha=[0]*(q+1); alpha[0]=1
    for i,w in enumerate(X):
        if i==0: continue
        j=level(w)
        if j<=q-1: alpha[j]+=1
        elif w not in Pset: alpha[q]+=1
    dq=sum(alpha)
    W0=nc*nL - q*dq + rho
    W=len(P)*nL - c
    assert nc==n
    assert p[1:q]==[1,n-1]+[0]*(q-3), p
    assert dq==m-pq
    assert nL==sum((q-j)*alpha[j] for j in range(q))
    assert W==W0+pq*(nL-q)
    defect=W0-rho-Phi(q,n)
    margin=W0-Phi(q,n)
    assert defect==-n*(n-1), (defect,-n*(n-1))
    assert margin==rho-n*(n-1)
    if verbose:
        print(f"q={q} n={n} D={D} e0={e0} m={m} c={c} rho={rho} p={p[1:q]} |L|={nL} d_q={dq} W0={W0} defect={defect} margin={margin}")
    return defect,margin

if __name__=="__main__":
    for q in [4,5,6,7,8]:
        for n in [3,4]:
            verify(q,n)
    print("ALL EXACT ASSERTIONS PASSED q=4..8, n=3,4")
