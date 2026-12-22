#!/usr/bin/env python3
"""Exact check of the numerical data used in the depth-10 theorem statement:
B_10(n), Phi_10(n), B_10(n)=Phi_10(n) for n>=10, and the top-layer
propagation inequalities with certified margins.  No floating point."""
from fractions import Fraction as F
from math import comb
from q10_core import Bfun, Phi, Kfun

marg = {1: F(0), 2: F(0) - F(Bfun(10,2)),
        3: F(25,2), 4: F(255,7), 5: F(50), 6: F(90), 7: F(147), 8: F(224)}
print('B10(n) n=1..10:', [Bfun(10,n) for n in range(1,11)])
print('Phi10(n) n=1..10:', [Phi(10,n) for n in range(1,11)])
for n in range(10, 40):
    assert Bfun(10,n) == Phi(10,n), n
print('B10(n)=Phi10(n) checked for 10<=n<40 (exact)')
worst = None
for n in range(3,10):
    for s in range(1,n):
        nu = n - s
        if nu > 8: continue
        req = F(Bfun(10,n)-Bfun(10,nu)-Phi(10,n)+Phi(10,nu)) - F(s*(3*s+1),2)
        slack = marg[nu] - req
        if worst is None or slack < worst[0]:
            worst = (slack, n, s, nu, req, marg[nu])
        assert slack >= 0, (n,s,nu,req,marg[nu])
print('top-layer propagation: all n=3..9, s=1..n-1 pass; tightest slack =', worst[0],
      'at n=%d s=%d n_U=%d (req=%s, margin=%s)' % (worst[1],worst[2],worst[3],worst[4],worst[5]))
print('K10 values 3..9:', [Kfun(10,n) for n in range(3,10)])
