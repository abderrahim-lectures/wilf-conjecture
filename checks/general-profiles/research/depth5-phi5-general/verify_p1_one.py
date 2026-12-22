#!/usr/bin/env python3
"""Exact rational checks for p1_one.md; sympy quantities are rational, never floats."""
from fractions import Fraction
from math import comb
import sympy as s

n,a=s.symbols('n a')
z=n-1-a
b,u,v,d,e,g,r,m,p5=s.symbols('b u v d e g r m p5')
C2=lambda x:x*(x-1)/2
C3=lambda x:x*(x-1)*(x-2)/6
C4=lambda x:x*(x-1)*(x-2)*(x-3)/24
B2=C2(n)
B3=C3(n+1)
CC=C3(a+2)+z*C2(a+1)
Q=B3-CC
Qother=a*C2(z+1)+C3(z+2)
assert s.factor(Q-Qother)==0
assert s.factor(6*Q-z*(z+1)*(2*a+n+1))==0

H=C4(n)+n*(n-1)*(n+5)/2
Gmain=H-n*z+(2*n-5)*b+(n-5)*(u+d)-5*(v+e+g)+r
T2=B2-b-u-v
T3=CC-d-e
M33=(n+1)*(b+u)-3*(d+e)
# Low identity.
lam0=3*(n+3)/(2*(n+1))
R0=C4(n)+n*(n-1)*(n-3)/4
Elow=(R0-n*z+lam0*Q+n*b+(n-s.Rational(1,2))*d+5*T2
      +lam0*T3+n/(n+1)*M33+s.Rational(1,2)*(2*r-e))
assert s.factor(Gmain.subs(g,0)-Elow)==0
# High identity, written with the cardinality slack before replacing it by p5.
lam1=(4*n+13)/(3*(n+1))
R1=C4(n)+(5*n**3-12*n**2+19*n)/18
M23=(n+1)*b-3*d
M24=(n+2)*d-4*g
card=m-n-(b+u+v+d+e+g)
Ehigh=(R1-n*z+lam1*Q+(n-2)*b/3+s.Rational(2,3)*card+s.Rational(13,3)*T2
       +lam1*T3+s.Rational(1,3)*(3*r-2*m-g)+s.Rational(2,3)*M23
       +M24+n/(n+1)*M33)
assert s.factor(Gmain-Ehigh)==0
# The endpoint inequalities used in Section 4.
assert s.expand(3*(n+3)*(n-1)-2*n*(n+1))==n**2+4*n-9
assert s.expand((4*n+13)*(n-1)-3*n*(n+1))==n**2+6*n-13
assert s.discriminant(15*n**2-24*n+19,n)<0
# Independent exact profile loop, stronger than just sampling the identities:
# verify R-nz+lambda Q >= R for both lambdas through n=150.
for n0 in range(3,151):
    assert R0.subs(n,n0)>=0
    assert R1.subs(n,n0)>0
    for a0 in range(n0):
        z0=n0-1-a0
        Q0=a0*comb(z0+1,2)+comb(z0+2,3)
        if Q0==comb(n0+1,3)-(comb(a0+2,3)+z0*comb(a0+1,2)):
            pass
        else:
            raise AssertionError((n0,a0,'Q'))
        lam00=Fraction(3*(n0+3),2*(n0+1))
        lam11=Fraction(4*n0+13,3*(n0+1))
        assert lam00*Q0>=n0*z0
        assert lam11*Q0>=n0*z0
print('OK: symbolic low and high identities, with arbitrary a=p2 and z=n-1-a=p3.')
print('OK: Q = B3-C3 = a*C(z+1,2)+C(z+2,3), and 6Q=z(z+1)(2a+n+1).')
print('OK: lambda0*Q >= n*z and lambda1*Q >= n*z for every profile with n<=150.')
print('OK: R0>=0 and R1>0 for every n=3..150; R1 cubic has negative derivative discriminant.')
