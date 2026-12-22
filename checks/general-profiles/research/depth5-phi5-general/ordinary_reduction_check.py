#!/usr/bin/env python3
"""Exact symbolic and rational checks for ordinary_reduction.md."""
from fractions import Fraction
from math import comb
import sympy as sp

# SymPy symbols for the identity checks; Python integers are used for tables.
n,k,q = sp.symbols('n k q', positive=True)
a,b,x,y,c,d,e,f,g,h = sp.symbols('a b x y c d e f g h')
rho,z,A,B,mu,tau = sp.symbols('rho z A B mu tau', nonnegative=True)
B2,B3,C4 = (sp.binomial(n,2),sp.binomial(n+1,3),sp.binomial(q+2,4))
K = sp.binomial(n,4)+n*(n-1)*(n+7)/2
T14=(k+2)*c-4*f; T15=(k+3)*f-5*h
T23=(q+1)*(a+b)-3*(c+d); T24=(q+2)*(c+d)-4*(f+g)
T33=(n+1)*(a+b+x)-3*(c+d+e)
ObjL=(3*n-5)*a+(2*n-5)*(b+c)+(n-5)*(x+d+f)-5*(y+e+g+h)
zeta=5-4*mu
SL=sp.Rational(1,2)*T14+T15+n/(n+1)*(T23+T33)+mu*T24
SL+=5*(B2-a-b-x-y)+(2*n+5)/(n+1)*(B3-c-d-e)+zeta*(C4+z-f-g)
RL=n*(2*n-q+1)/(n+1)*a+n*(n-q)/(n+1)*b
RL+=-(k*(n+1)+2*mu*(q+2)*(n+1)-4*n**2-8*n+2)/(2*(n+1))*c
RL+=(n*(n+4)-mu*(q+2)*(n+1))/(n+1)*d+(n-k-1)*f+(1-zeta)*z
ML=K-5*B2-(2*n+5)/(n+1)*B3-zeta*C4+2
# At fixed profiles, ML is reduced further by ns+2nt below.
s,t = sp.symbols('s t', nonnegative=True)
LHS_L=K-n*(s+2*t)+rho+ObjL
assert sp.simplify(LHS_L-(ML-n*(s+2*t)+rho-2-z+SL+RL))==0

lamH=2*n/(n+1); nuH=3*(n+3)/(n+1)
ObjH=2*ObjL+(a+b+x+y+c+d+e+f+g+h)
# High identity, with mu=mu_H and fourfold multiplier tau_H=9-4*mu.
SH=A*T14+B*T15+lamH*(T23+T33)+mu*T24+9*(B2-a-b-x-y)
SH+=nuH*(B3-c-d-e)+(9-4*mu)*(C4-f-g)
delta=(2*n*(n+4)-mu*(q+2)*(n+1))/(n+1)
RH=2*n*(2*n-q+1)/(n+1)*a+2*n*(n-q)/(n+1)*b+(2*n-A*(k+2))*c
RH+=delta*(c+d)+(2*n+4*A-B*(k+3))*f+(5*B-9)*h
MH=2*K+n-2*n*(s+2*t)-9*B2-nuH*B3-(9-4*mu)*C4
LHS_H=2*K+n-2*n*(s+2*t)+ObjH
assert sp.simplify(LHS_H-(MH+SH+RH))==0

# Profile constants and exact high small-n table.
def C(N,r):return comb(N,r) if N>=r>=0 else 0

def constants(kk,ss,tt):
    N=kk+ss+tt;qq=kk+ss
    KK=Fraction(C(N,4))+Fraction(N*(N-1)*(N+7),2)
    muL=min(Fraction(5,4),Fraction(N*(N+4),(N+1)*(qq+2)))
    ze=5-4*muL
    low=KK-N*ss-2*N*tt-5*C(N,2)-Fraction(2*N+5,N+1)*C(N+1,3)
    low-=ze*(C(kk+2,4)+ss*C(kk+1,3))
    low+=2
    muH=min(Fraction(9,4),Fraction(2*N*(N+4),(N+1)*(qq+2)))
    ta=9-4*muH
    high=2*KK+N-2*N*ss-4*N*tt-9*C(N,2)-Fraction(3*(N+3),N+1)*C(N+1,3)-ta*C(qq+2,4)
    return low,high

small_high=[];bad_low=[]
for N in range(3,81):
    hi_min=None
    for kk in range(2,N+1):
        for ss in range(N-kk+1):
            tt=N-kk-ss
            if ss+tt==0:continue
            lo,hi=constants(kk,ss,tt)
            if hi_min is None or hi<hi_min:hi_min=hi
            if lo<0:bad_low.append((N,kk,ss,tt,lo))
    if N<=7:small_high.append((N,hi_min))
    if N>=8:
        crude=Fraction(N*(N-7)*(N*N+5*N-26),24)
        assert crude>0
print('SYMBOLIC LOW AND HIGH IDENTITIES PASSED')
print('HIGH small-n minima:',small_high)
print('HIGH crude formula n(n-7)(n^2+5n-26)/24 positive for n>=8')
print('LOW negative constants through n=80:',bad_low)
print('EXACT CHECKS FINISHED')

# Exact clipped-low polynomial bounds cited in the report.
Tpoly=(n**2-3*n+8)*(n**2+n+6)/24
polys=[Tpoly-2*n*(n-3),Tpoly-n*(2*n-5),Tpoly-n*(2*n-4)]
for i,P in enumerate(polys):
    print('CLIPPED_POLY',i,sp.expand(24*P),'values n=3..7:',[P.subs(n,N) for N in range(3,8)])
    if i<2:
        assert all(P.subs(n,N)>0 for N in range(3,8))
    if i==0:
        assert sp.expand(24*P)==n**4-2*n**3-37*n**2+134*n+48
    if i==1:
        assert sp.expand(24*P)==n**4-2*n**3-37*n**2+110*n+48
    if i==2:
        assert sp.expand(24*P)==n**4-2*n**3-37*n**2+86*n+48
print('For n>=8 each polynomial contains n^2(n^2-2n-37)>0 plus positive linear/constant terms; values at n=3..7 printed above.')
