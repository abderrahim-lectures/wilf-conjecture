#!/usr/bin/env python3
"""Exact check of the general boundary defect proposition at n=q (q>=10).

Checks, with Python integers/Fractions only:
  * F_q^(q-2)(q) = A/(q-1), F_q^(q-3)(q) = -B(q-3)/(q-1),
    (F_q^(q-2)+F_q^(q-3))/2 = B(5-q)/(2(q-1)) < 0  (q>=6),
    where A=binom(2q-4,q-2), B=binom(2q-5,q-3);
  * for every b3=1..q-1 the type-capacity ratio
      Inc(b3)/binom(2q-4,q-2)
    is <= (3q-7)/(4q-10) <= (q-3)/(q-1) = rho_req  (q>=10).
Hence for n=q, p_{q-1}=0 and (P_3<q or (P_3=q and p_3>=1)): R_q>0.
"""
from math import comb
from fractions import Fraction as F

def Fvals(q, n):
    Cn = comb(n+q-3, q-1)
    return [q*comb(n+k-2, k) - (n-1)*comb(n+k-2, k-1) - Cn
            for k in range(1, q+1)]

def check_q(q):
    n = q
    fv = Fvals(q, n)
    A = comb(2*q-4, q-2)
    B = comb(2*q-5, q-3)
    # closed forms at n=q
    assert fv[q-3] == F(A, q-1)          # k=q-2
    assert fv[q-4] == -F(B*(q-3), q-1)   # k=q-3
    assert fv[q-3] + fv[q-4] == -F(B*(q-5), q-1)
    assert fv[q-3] + fv[q-4] < 0
    # P_3<q bound: rho0=1/2, Mneg=fv[q-4], Fpos=fv[q-3]
    assert fv[q-4]*(F(1,2)) + fv[q-3]*F(1,2) < 0
    # P_3=q, p3=b3>=1: uniform capacity bound
    r = q-2
    Br = comb(2*q-4, q-2)
    bound_b3 = F(3*q-7, 4*q-10)
    for b3 in range(1, q):
        b12 = q-1-b3
        inc = comb(b12+r-1, r) + b3*comb(b12+r-2, r-1)
        ratio = F(inc, Br)
        assert ratio <= bound_b3, (q, b3, ratio, bound_b3)
        # elementary proof inequality b3*C(2q-5-b3,r-1) <= C(2q-6,r-1)
        if b3 == 1:
            lhs = comb(2*q-6, r-1)
        else:
            lhs = b3*comb(2*q-5-b3, r-1) if 2*q-5-b3 >= r-1 else 0
        assert lhs <= comb(2*q-6, r-1)
    # compare bound_b3 <= (q-3)/(q-1) for q>=10
    assert bound_b3 <= F(q-3, q-1), (q, bound_b3, F(q-3, q-1))
    # check F_q bound with rho=bound_b3 is <0 (hence R_q>0)
    rho = bound_b3
    Fbnd = fv[q-4]*(1-rho) + fv[q-3]*rho
    assert Fbnd < 0, (q, Fbnd)

if __name__ == '__main__':
    for q in range(6, 81):
        if q >= 10:
            check_q(q)
        else:
            # still check closed forms and P_3<q bound
            n = q; fv = Fvals(q, n)
            A = comb(2*q-4, q-2); B = comb(2*q-5, q-3)
            assert fv[q-3] == F(A, q-1)
            assert fv[q-4] == -F(B*(q-3), q-1)
            assert fv[q-3] + fv[q-4] < 0
    print('GENERAL BOUNDARY DEFECT CHECKS PASSED for q=6..80 (n=q, q>=10 for P3=q,p3>=1).')
    print('  P3<q:  F_q <= -B(5-q)/(2(q-1)) < 0 for all q>=6.')
    print('  P3=q,p3>=1: rho <= (3q-7)/(4q-10) <= (q-3)/(q-1) and F_q<0 for all q>=10.')
