#!/usr/bin/env python3
"""Enumerate Bacher collision-free h-regular parameters and find E0(h,a/b,ell)
close below Phi_q(ell), where q=floor(h*a'/b') (Farey interval (a'/b',a/b])."""
from fractions import Fraction
from math import comb, gcd, floor

def Phi(q,n): return n*n - comb(n+q-2,q-1)
def E0_formula(h,a,b,ap,bp,ell):
    def phi(i): return Fraction((-i*a)%b, b)
    def multichoose(k,i): return 1 if i==0 else comb(k+i-1,i)
    sh=multichoose(ell-1,h); s=multichoose(ell,h)
    val=Fraction(-(h-1)*sh,1)
    val += ell*sum(phi(h-i)*multichoose(ell-1,i) for i in range(h))
    val -= phi(h)*s
    assert val.denominator==1, (val,)
    return int(val)

def farey(N):
    fr=sorted({Fraction(a,b) for b in range(1,N+1) for a in range(0,3*b+1) if gcd(a,b)==1})
    return fr

def find(HMAX=24):
    hits=[]
    for h in range(3,HMAX+1):
        fr=farey(h)
        pos={x:i for i,x in enumerate(fr)}
        for idx,ab in enumerate(fr):
            if not (Fraction(1)<ab<=Fraction(3)): continue
            # predecessor in F_h
            apbp=fr[idx-1] if idx>0 else None
            if apbp is None: continue
            a,b=ab.numerator,ab.denominator; ap,bp=apbp.numerator,apbp.denominator
            if b+bp<=h: continue
            # q = floor(h*ap/bp)? formula q= h ap/bp - phip_h = floor(h ap/bp) when phip_h>0; if phip_h=0 then q=exact? floor same.
            q=(h*ap)//bp
            if q<4: continue
            for ell in range(3,q):
                E0=E0_formula(h,a,b,ap,bp,ell)
                P=Phi(q,ell)
                gap=P-E0
                # x=0 defect d=gap; want 1<=d<=maybe 1000 (potential rho<278 if d<=277 and rho small; also x>0 can reduce by ell*x)
                if 0<gap<=5000:
                    hits.append((gap,q,ell,h,a,b,ap,bp,E0,P))
        print('done h',h,'hits',len(hits),flush=True)
    hits.sort()
    for rec in hits[:100]:
        print(rec)
    return hits

if __name__=='__main__':
    import sys
    H=int(sys.argv[1]) if len(sys.argv)>1 else 18
    find(H)
