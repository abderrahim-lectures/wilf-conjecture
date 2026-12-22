#!/usr/bin/env python3
"""Exact checks for the sharpness dichotomies of B_q(n) vs Phi_q(n)."""
from math import comb
def U(n,j): return comb(n+j-1,j)
def Bband(q,n): return min((q-k)*(n*n-U(n,k)) for k in range(1,q+1))
def Phi(q,n): return n*n-comb(n+q-2,q-1)
# 1. strict improvement k=q-2 for q>=7, 2<=n<=q-1
for q in range(7,301):
    for n in range(2,q):
        assert 2*(n*n-U(n,q-2)) < n*n-U(n,q-1),(q,n)
print("k=q-2 strict improvement verified for 7<=q<=300, 2<=n<=q-1")
# 2. equality B_q(n)=Phi_q(n) on the claimed ranges (finite grid)
for q in range(4,7):
    for n in range(1,101):
        assert Bband(q,n)==Phi(q,n),(q,n)
for q in range(7,101):
    for n in [1]+list(range(q,101)):
        assert Bband(q,n)==Phi(q,n),(q,n)
print("B_q(n)=Phi_q(n) verified: q<=6,n<=100; 7<=q<=100,n=1 or n>=q")
# 3. elementary lower bound C(2n-2,n-1)>n^3 for n>=7
from math import comb as C
assert all(C(2*n-2,n-1)>n**3 for n in range(7,200))
# ratio C(2n,n)/C(2n-2,n-1) = 4-2/n; and (n+1)^3/n^3 <= (8/7)^3
assert 4-2/7 > (8/7)**3
print("elementary binomial lower bound base/ratio checks PASS")

# 4. EXACT sharpness of B_q(n) as minimum over feasible Boolean band arrays:
# suffix array t_r = k+1-r (r=2..k) has objective exactly (q-k)(n^2-U_k).
for q in range(4,40):
    for n in range(1,20):
        best=None
        for k in range(1,q+1):
            # feasible suffix lengths t_r=k+1-r for r=2..k
            t={r:k+1-r for r in range(2,k+1)}
            assert all(1<=t[r]<=q+1-r for r in t)
            assert all(t[r]>t[r+1] for r in range(2,k))
            val=n*(n-1)*(q-1)+sum(comb(n+r-2,r)*(n*(t[r]-1)-q) for r in t)
            assert val==(q-k)*(n*n-U(n,k))
            if best is None or val<best: best=val
        assert best==Bband(q,n)
print("exact Boolean-minimizer sharpness of B_q(n) verified q<40,n<20")
