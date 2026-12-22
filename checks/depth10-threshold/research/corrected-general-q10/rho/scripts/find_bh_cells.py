#!/usr/bin/env python3
from fractions import Fraction
from math import comb, gcd
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def E0_formula(h,a,b,ap,bp,ell):
    def phi(i): return Fraction((-i*a)%b,b)
    def mc(k,i): return 1 if i==0 else comb(k+i-1,i)
    sh=mc(ell-1,h); s=mc(ell,h)
    val=Fraction(-(h-1)*sh,1)+ell*sum(phi(h-i)*mc(ell-1,i) for i in range(h))-phi(h)*s
    assert val.denominator==1
    return int(val)
def farey(N):
    return sorted({Fraction(a,b) for b in range(1,N+1) for a in range(0,3*b+1) if gcd(a,b)==1})
HMAX=30
res=[]
for h in range(3,HMAX+1):
    fr=farey(h); pos={x:i for i,x in enumerate(fr)}
    for idx,ab in enumerate(fr):
        a,b=ab.numerator,ab.denominator
        if b!=h or not (1<Fraction(a,b)<=3): continue
        # predecessor in F_h
        if idx==0: continue
        apbp=fr[idx-1]; ap,bp=apbp.numerator,apbp.denominator
        if b+bp<=h: continue
        q=(h*ap)//bp
        if q<4: continue
        for ell in range(3,q):
            E0=E0_formula(h,a,b,ap,bp,ell)
            P=Phi(q,ell); gap=P-E0
            if gap>0:
                d=gap%ell
                if d==0: d=ell
                res.append((d,gap,q,ell,h,a,b,ap,bp,E0,P))
res.sort()
print('total cells gap>0:',len(res))
for r in res[:80]: print(r)
