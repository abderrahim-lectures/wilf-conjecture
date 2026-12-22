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
    return None

def eval_family(h, a,b,ap,bp, Delta):
    d=max(Delta)
    m=(b+bp)*(h*d+1)-b*bp*d
    gbase=(a+ap)*(h*d+1)-a*bp*d
    Gamma=sorted(gbase+dd for dd in Delta)
    cmax=max(Gamma); c=h*cmax+1-m
    if c<=0: return None
    q=(c+m-1)//m; rho=q*m-c
    if not (m<min(Gamma) and max(Gamma)<3*m): return None
    seen={}; level_counts=[0]*(q+1); cur={0}
    for i in range(0,h+1):
        if i==0: cur={0}
        else: cur={x+g for x in cur for g in Gamma}
        exp=comb(len(Gamma)+i-1,i)
        if len(cur)!=exp: return None
        for lam in cur:
            r=lam%m
            if r in seen: return None
            seen[r]=(i,lam)
            j=(lam+rho)//m
            if not (0<=j<=q): return None
            level_counts[j]+=1
    if min(cur)!=min(cur): pass
    cur2={x+g for x in cur for g in Gamma}
    if min(cur2)<=c+m: return None
    if not (min(cur)>=c and max(cur)<c+m): return None
    total=len(seen); p_q=m-total
    if p_q<0: return None
    prof=[0]*(q-1); prof[0]+=1
    for g in Gamma:
        if g<c:
            j=(g+rho)//m
            if 1<=j<=q-1: prof[j-1]+=1
        else: return None
    n=sum(prof)
    if n!=len(Gamma)+1: return None
    Lsize=sum((q-i)*level_counts[i] for i in range(q))
    W0=n*Lsize-q*sum(level_counts)+rho
    return dict(h=h,m=m,c=c,q=q,rho=rho,n=n,prof=tuple(prof),pq=p_q,W0=W0,alpha=level_counts)

if __name__=='__main__':
    import sys
    cnt=0
    for h in range(4,13):
        for qq in range(1,4*h+1):
            for pp in range(1,4*h+1):
                if gcd(pp,qq)!=1: continue
                x=Fraction(pp,qq)
                if x<=0 or x>3: continue
                fi=farey_interval(h,x)
                if not fi: continue
                ap,bp,a,b=fi
                for B in [h+1, 2*h+2]:
                    for k in range(2,7):
                        D=[0]+[B**i for i in range(1,k+1)]
                        r=eval_family(h,a,b,ap,bp,D)
                        if r and r['prof'][1]>0 and len([v for v in r['prof'][2:] if v])==0:
                            cnt+=1
                            print('MIXED',r['h'],'frac',a,b,'B',B,'k',k,'q',r['q'],'n',r['n'],'p',r['prof'],'pq',r['pq'],'W0',r['W0'])
                            if cnt>30: sys.exit()
    print('done mixed found',cnt)
