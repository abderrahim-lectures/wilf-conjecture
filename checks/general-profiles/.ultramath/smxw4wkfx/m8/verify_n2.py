#!/usr/bin/env python3
"""Exact integer verification for the n=2 theorem (all profiles, all q>=2)."""
from math import gcd, comb

def brute(m, x, c):
    lim = c + m
    inS = [False]*(lim+1); inS[0]=True
    for z in range(1, lim+1):
        inS[z] = True if z >= c else ((z>=m and inS[z-m]) or (z>=x and inS[z-x]))
    assert not inS[c-1]
    q = (c+m-1)//m; rho = q*m-c
    X=[]
    for r in range(m):
        z=r
        while not inS[z]: z+=m
        X.append(z)
    P=[]
    for z in range(1, c+m):
        if not inS[z]: continue
        if not any(inS[a] and inS[z-a] for a in range(1,z)): P.append(z)
    L=sum(1 for z in range(c) if inS[z])
    n=sum(1 for p in P if p<c)
    dq=sum(1 for z in range(c,c+m) if any(inS[a] and inS[z-a] for a in range(1,z)))
    W0=n*L-q*dq+rho
    alpha=[0]*(q+1); alpha[0]=1
    for z in X:
        if z==0: continue
        lev=(z+rho)//m
        if lev<=q-1: alpha[lev]+=1
        elif z not in P: alpha[q]+=1
    assert dq==sum(alpha)
    assert L==sum((q-i)*alpha[i] for i in range(q))
    return q,rho,n,dq,W0,alpha

def formula(m,x,c):
    q=(c+m-1)//m; rho=q*m-c
    g=gcd(m,x); ell=m//g
    K=min(ell-1,(c+m-1)//x)
    j=(x+rho)//m; t=x-j*m
    bs=[(r*t+rho)//m for r in range(1,K+1)]
    W0=(K+1)*(q-j*K)+rho-2*sum(bs)
    return K,j,t,bs,W0

def main():
    # (A) exhaustive from definitions
    tested=0; minW0=10**9
    for q in range(2,9):
        for m in range(2,16):
            for rho in range(m):
                c=q*m-rho
                for x in range(m+1,c):
                    if x%m==0: continue
                    reach=[False]*c; reach[0]=True
                    for z in range(1,c):
                        reach[z]=(z>=m and reach[z-m]) or (z>=x and reach[z-x])
                    if reach[c-1]: continue
                    Q,R,n,dq,W0,alpha=brute(m,x,c)
                    if n!=2: continue
                    K,j,t,bs,W0f=formula(m,x,c)
                    assert W0f==W0 and K+1==dq and Q==q and R==rho
                    assert W0>=0
                    tested+=1; minW0=min(minW0,W0)
    print(f"(A) exhaustive definition check: {tested} n=2 semigroups, min W0={minW0}")

    # (B) larger formula range
    tested2=0; minW02=10**9
    for q in range(2,13):
        for m in range(2,41):
            for rho in range(m):
                c=q*m-rho
                for x in range(m+1,c):
                    if x%m==0: continue
                    g=gcd(m,x); ell=m//g; res=(c-1)%m
                    if any((r*x)%m==res and r*x<=c-1 for r in range(min(ell,(c-1)//x+1))): continue
                    K,j,t,bs,W0=formula(m,x,c)
                    assert W0>=0
                    tested2+=1; minW02=min(minW02,W0)
    print(f"(B) formula check: {tested2} n=2 semigroups, min W0={minW02}")

    # (C) floor-residue lemma exhaustive signed t and rho
    cnt=0
    for m in range(2,41):
        for t in range(-(m-1),m):
            if t==0: continue
            ell=m//gcd(m,abs(t))
            for K in range(1,ell):
                for rho in range(m):
                    b=[(r*t+rho)//m for r in range(1,K+1)]
                    assert (K+1)*b[-1]+rho-2*sum(b)>=0
                    cnt+=1
    print(f"(C) floor-residue lemma: {cnt} parameter triples pass")
    print("ALL EXACT CHECKS PASSED")

if __name__=='__main__': main()
