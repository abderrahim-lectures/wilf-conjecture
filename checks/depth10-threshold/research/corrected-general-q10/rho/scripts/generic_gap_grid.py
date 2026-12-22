#!/usr/bin/env python3
"""Grid search over generic concentrated band tables (s=0, no collisions)
to find minimum strong gap S_q(u) over u_1<...<u_b in (0,1)."""
from math import comb
import sys

def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def multiset_sums(b,r,us):
    # all sums of r with repetition from us, as float (grid rationals)
    res=[]
    def rec(i,rem,s):
        if i==b-1:
            res.append(s+rem*us[i]); return
        for x in range(rem+1): rec(i+1,rem-x,s+x*us[i])
    rec(0,r,0.0)
    return res

def strong_gap_from_u(q,n,us):
    b=n-1
    S=K(q,n)
    for r in range(2,q+1):
        for U in multiset_sums(b,r,us):
            j=r+int(U//1.0)  # floor
            # avoid exact integer issues: grid rationals could hit integer; perturb? use tiny eps
            if j<=q:
                S += (n*(q-j)-q)
    return S

def search(q,n,G=60):
    b=n-1
    best=(10**18,None)
    if b==2:
        for i in range(1,G):
            u1=i/G+1e-7
            for k in range(i+1,G):
                u2=k/G+1e-7
                S=strong_gap_from_u(q,n,[u1,u2])
                if S<best[0]: best=(S,(u1,u2))
    elif b==3:
        for i in range(1,G-1):
            for k in range(i+1,G-1):
                for l in range(k+1,G):
                    S=strong_gap_from_u(q,n,[i/G+1e-7,k/G+1e-7,l/G+1e-7])
                    if S<best[0]: best=(S,(i/G,k/G,l/G))
    elif b==4:
        G2=25
        for i in range(1,G2-2):
            for k in range(i+1,G2-1):
                for l in range(k+1,G2):
                    for m in range(l+1,G2+1):
                        S=strong_gap_from_u(q,n,[i/G2+1e-7,k/G2+1e-7,l/G2+1e-7,m/G2+1e-7])
                        if S<best[0]: best=(S,(i/G2,k/G2,l/G2,m/G2))
    return best

if __name__=='__main__':
    for n in [3,4,5]:
        print('n',n)
        for q in range(10,31):
            G=80 if n==3 else (20 if n==4 else 10)
            b,u=search(q,n,G)
            if b<0: print(' q',q,'min',b,'at',u,'u*s=',tuple(round(x,3) for x in u))
