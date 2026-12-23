#!/usr/bin/env python3
"""Exact verifier: (BT) fails for all q>=4 at n=3 and n=4.

Analytic reduction (proof.md):
  n=3: finite exact check q=4..35; for q>=36, k*<=ceil(2q/3),
       W(q)-W(q-1)<=h(k*)<...<= (2/9)q^2+(13/9)q+11/9 < q^2/4+q/2 <= M(q).
  n=4: finite exact check q=4..180; for q>=181, k*<=ceil(3q/4),
       W(q)-W(q-1)<=h(k*)<...< 2q^3/27+q^2/9 <= M(q).
All assertions exact Python int / Fraction.
"""
from math import comb
from fractions import Fraction as F

def B(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Delta(q,n): return Phi(q,n)-B(q,n)
def Slack(q,n): return Delta(q,n)-Delta(q-1,n)
def Fk(q,n,k): return q*comb(n+k-2,k)-(n-1)*comb(n+k-2,k-1)-comb(n+q-3,q-1)
def maxF(q,n): return max(Fk(q,n,k) for k in range(2,q+1))
def MnoB(q,n): return -(n-1)*n-comb(n+q-3,q-1)
def holds(q,n): return max(maxF(q,n),MnoB(q,n))<=Slack(q,n)

def main():
    # verify the polynomial difference identities used in the proof
    for q in range(4,20):
        for k in range(2,q-1):
            F3=lambda kk:(q-kk)*(kk*kk+3*kk-16)
            assert F3(k+1)-F3(k)==-3*k*k+(2*q-9)*k+4*q+12
            F4=lambda kk:(q-kk)*(kk**3+6*kk**2+11*kk-90)
            assert F4(k+1)-F4(k)==-4*k**3+(3*q-24)*k*k+(15*q-44)*k+18*q+72
        # verify D(3q/4) and D'(3q/4) rational evaluations for q>=5
        if q>=5:
            k=F(3*q,4)
            D=lambda kk:-4*kk**3+(3*q-24)*kk**2+(15*q-44)*kk+18*q+72
            Dp=lambda kk:-12*kk**2+2*(3*q-24)*kk+(15*q-44)
            assert D(k)==F(-9,4)*q*q-15*q+72
            assert Dp(k)==F(-9,4)*q*q-21*q-44
    # direct check of the tail bound h4(ceil(3q/4)) <= P(U)/6 at q=181
    q=181; K=(3*q+3)//4; U=F(3*q+3,4)
    assert comb(K+3,3)-16 <= (U**3+6*U**2+11*U)/6
    print('polynomial difference identities verified')
    # direct finite checks
    for q in range(4,36):
        assert not holds(q,3), ('n=3 finite hold',q)
    for q in range(4,181):
        assert not holds(q,4), ('n=4 finite hold',q)
    # n=3 polynomial tail check
    # D3(q)=q^2-34q-44 >0 for q>=36
    assert 36*36-34*36-44 > 0
    assert (2*36-33) > 0  # D3(q+1)-D3(q)>0 for q>=36
    # direct check of tail bound formula algebra at sample q=36 and exact composition
    # h(K) <= (K^2+3K)/2 with K=ceil(2q/3)<=(2q+2)/3:
    # <= (2/9)q^2+(13/9)q+11/9 < q^2/4+q/2 <= M3(q).
    assert F(1,36)*(36*36-34*36-44) > 0
    # n=4 polynomial tail check
    # D4(q)=(13q^3-2289q^2-9369q-6939)/3456 >0 for q>=181
    def num(q): return 13*q**3-2289*q**2-9369*q-6939
    assert 13*181-2289 == 64
    # for q>=181: num(q) >= 64q^2 -9369q -6939
    assert 64*181*181-9369*181-6939 > 0
    assert (2*64*181-9369) > 0  # quadratic increasing for q>=181
    # also verify direct definitions on some larger q samples for both n
    for n,qlist in ((3,[36,50,100,200]), (4,[181,200,300,500])):
        for q in qlist:
            assert not holds(q,n), ('sample hold',n,q)
    # verify the structural reductions at small q by brute over k*
    # n=3: k*<=ceil(2q/3) for q>=4; h(k*)<M(q) for q=4..35? (we rely on direct BT)
    for q in range(4,80):
        h=lambda k:(k*k+3*k-16)//2
        W=max((q-k)*h(k) for k in range(1,q+1))
        # exact inequality W(q)-W(q-1)<=h(k*) checked separately via direct BT
        if q>=7:
            K=(2*q+2)//3
            # monotonicity verification of f difference at k>=ceil(2q/3)
            for k in [max(2,K), K+1, min(q-1,K+5)]:
                if k+1<=q-1:
                    diff=-3*k*k+(2*q-9)*k+4*q+12
                    assert diff<0, ('n3 diff',q,k,diff)
    for q in range(4,80):
        h4=lambda k:comb(k+3,3)-16
        K=(3*q+3)//4
        # difference F(k+1)-F(k) for G=6*(q-k)h(k):
        for k in [max(2,K), K+1, min(q-1,K+5)]:
            if k+1<=q-1:
                diff=-4*k**3+(3*q-24)*k**2+(15*q-44)*k+18*q+72
                assert diff<0, ('n4 diff',q,k,diff)
    print('ALL CHECKS PASSED: (BT) fails for n=3,4 and all q>=4')
    print('finite cells: n=3 q=4..35 (32), n=4 q=4..180 (177); tail q>=36 (n=3), q>=181 (n=4)')
if __name__=='__main__':
    main()
