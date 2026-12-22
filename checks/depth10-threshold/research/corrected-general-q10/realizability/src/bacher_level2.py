#!/usr/bin/env python3
from math import comb,gcd
from fractions import Fraction

def farey_interval(h,x):
    fr=[]
    for b in range(1,h+1):
        for a in range(0,4*h*b+1):
            if gcd(a,b)==1: fr.append(Fraction(a,b))
    fr=sorted(set(fr))
    for i in range(len(fr)-1):
        if fr[i]<x<=fr[i+1] and fr[i].denominator+fr[i+1].denominator>h:
            return fr[i].numerator,fr[i].denominator,fr[i+1].numerator,fr[i+1].denominator
    raise ValueError

def inv_h_regular(Gamma,h,verbose=False):
    Gamma=sorted(Gamma); n=len(Gamma)+1
    # check h-regular: compute sums iteratively, collision-free residues mod m
    # need m,gbase from Gamma: m unknown; compute from formula outside; pass?
    return None

def eval_family(h, a,b,ap,bp, Delta, verbose=False):
    d=max(Delta)
    m=(b+bp)*(h*d+1)-b*bp*d
    gbase=(a+ap)*(h*d+1)-a*bp*d
    Gamma=sorted(gbase+dd for dd in Delta)
    cmax=max(Gamma); c=h*cmax+1-m
    if c<=0: return None
    q=(c+m-1)//m; rho=q*m-c
    if not (m<min(Gamma) and max(Gamma)<3*m): return None
    # check collision-free h-regular: sums i=0..h, residues distinct, levels <=q
    seen={}; level_counts=[0]*(q+1); cur={0}; ok=True
    for i in range(0,h+1):
        if i==0: cur={0}
        else: cur={x+g for x in cur for g in Gamma}
        exp=comb(len(Gamma)+i-1,i)
        if len(cur)!=exp: return None  # B_h fail
        for lam in cur:
            r=lam%m
            if r in seen: return None
            seen[r]=(i,lam)
            j=(lam+rho)//m
            if not (0<=j<=q): return None
            level_counts[j]+=1
    # check hGamma in [c,c+m) and (h+1)Gamma min>c+m
    cur2={x+g for x in cur for g in Gamma}
    if min(cur2)<=c+m: return None
    # check hGamma min/max inside [c,c+m)
    # cur is hGamma
    if not (min(cur)>=c and max(cur)<c+m): return None
    # Apéry = sums i<=h plus right gens P_q count m-total
    total=len(seen)
    p_q=m-total
    if p_q<0: return None
    # profiles:
    prof=[0]*(q-1)
    prof[0]+=1  # multiplicity m is always primitive in level 1
    # primitives below c = Gamma; assign levels
    for g in Gamma:
        if g<c:
            j=(g+rho)//m
            if 1<=j<=q-1: prof[j-1]+=1
        else:
            return None
    n=sum(prof)
    if n!=len(Gamma)+1: return None
    alpha=level_counts[:]
    Lsize=sum((q-i)*alpha[i] for i in range(q))
    d_q=sum(alpha)
    W0=n*Lsize-q*d_q+rho
    if verbose:
        print('h',h,'m',m,'c',c,'q',q,'rho',rho,'n',n,'prof',prof,'pq',p_q,'W0',W0)
    return dict(h=h,m=m,c=c,q=q,rho=rho,n=n,prof=tuple(prof),pq=p_q,W0=W0,alpha=alpha)

if __name__=='__main__':
    # test original Bacher style
    for h in [5,7,10,13,19]:
        for frac in [Fraction(70,42),Fraction(22,19)]:
            try: ap,bp,a,b=farey_interval(h,frac)
            except Exception: continue
            # base Delta
            base=20
            k=5; Delta=[0]+[base**i for i in range(1,k+1)]
            # try adding large elements and removing highest
            for extra_L in [0, 10**6, 10**7, 10**8, 5*10**8, 10**9]:
                for nd in range(3,7):
                    D=[0]+[base**i for i in range(1,nd)]
                    if extra_L: D=D+[extra_L]
                    res=eval_family(h,a,b,ap,bp,D)
                    if res and res['prof'][1]>0:
                        print('FOUND',res)
