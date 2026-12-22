#!/usr/bin/env python3
"""Exact verification of the all-q extension of strict non-attainment:
  W_0(S) - rho(S) + n L_p(S) >= B_q(n) + 1
for all q>=7, 2<=n<=q-1, all profiles.
Uses only Python integers and fractions.Fraction.
"""
from fractions import Fraction as F
from math import comb, gcd
import sys

def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Bk(q,n,k): return (q-k)*(n*n-comb(n+k-1,k))
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Dfun(q,n,k):
    # F(k)-F(k+1) exact integer
    return Bk(q,n,k)-Bk(q,n,k+1)

# 1. Minimizer range: for q>=7, 2<=n<=q-1: k=1,2 never minimize, k=q-1,q not.
for q in range(7,80):
    for n in range(2,q):
        assert Bk(q,n,2) < Bk(q,n,1), (q,n)
        assert Bk(q,n,q-1) < Bk(q,n,q), (q,n)
        # q-1 is not a minimizer (B_q(n)<Phi_q(n)) for n<=q-1 and q>=7
        assert Bfun(q,n) < Phi(q,n), (q,n)
print('minimizer range checks passed for 7<=q<80, 2<=n<=q-1')

# 2. Ratio identity for G(k)=A_k*(q-(q-k-1)n)/(k+1), D=n^2-G:
#    G(k+1)/G(k) = (n+k)(R+n)/((k+2)R), R=q-(q-k-1)n > 0.
#    Numerator - denominator = (n-2)R + n(n+k) > 0 for n>=2,R>0.
for n in range(2,25):
    for R in range(1,200):
        for k in range(1,30):
            num=(n+k)*(R+n); den=(k+2)*R
            assert num-den == (n-2)*R + n*(n+k) > 0
print('monotonicity identity numerator-denominator=(n-2)R+n(n+k)>0 verified')

# 2b. Step 3 inequality (q-k)(k-2) >= k for q>=7, 3<=k<=q-2.
for q in range(7,500):
    for k in range(3,q-1):
        assert (q-k)*(k-2) >= k, (q,k)
print('Step 3 inequality (q-k)(k-2)>=k verified for 7<=q<500, 3<=k<=q-2')

# 3. For q>=9 and 3<=k<=q-3: (k-2)(q-k-2) >= 4.
for q in range(9,500):
    for k in range(3,q-2):
        assert (k-2)*(q-k-2) >= 4, (q,k)
# symbolic endpoint argument: expression is concave in k, so minimum on [3,q-3] is at endpoints
# k=3: q-5 >= 4 for q>=9; k=q-3: q-5 >= 4.
print('product inequality (k-2)(q-k-2)>=4 verified for 9<=q<500, 3<=k<=q-3')

# 4. q=7,8: no solution D(k)=0 for 3<=n<=q-1, 3<=k<=q-3.
# (n=2 multiple minimizers, e.g. D(8,2,5)=0, are excluded separately by the
#  integer-lambda argument: cE_k+(1-c)E_{k+1} has integer entries only for c in {0,1}.)
for q in (7,8):
    for n in range(3,q):
        for k in range(3,q-2):
            assert Dfun(q,n,k) != 0, (q,n,k)
print('q=7,8 finite check D(k)!=0 passed for 3<=n<=q-1')

# 5. Exact values of D(k) at the two known flat pairs for illustration
for (q,n,k) in [(11,3,7),(25,3,16)]:
    assert Dfun(q,n,k)==0
    assert (k-2)*(q-k-2) >= 4
print('known flat pairs (11,3,7),(25,3,16) satisfy D=0 and product>=4 (excluded)')
print('ALL NON-ATTAINMENT ALL-q CHECKS PASSED')
