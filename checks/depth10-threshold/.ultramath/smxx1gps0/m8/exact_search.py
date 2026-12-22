from fractions import Fraction as F
from math import comb
from collections import Counter

def exact_all1(q,n,delta,eps):
    s=n-1
    L=s
    tot=n*(n-1)*(q-1)-n*L
    dist=Counter()
    def rec(idx,r,es,nuvec):
        nonlocal tot
        if idx==s:
            if r>=2:
                E=(r-1)*delta+es
                e=E.numerator//E.denominator
                j=r+1+e
                if j<=q:
                    tot += n*(q-j)-q
                    dist[j]+=1
            return
        for nu in range(0,q-r+1):
            rec(idx+1,r+nu,es+nu*eps[idx],nuvec+[nu])
    rec(0,0,F(0),[])
    return tot, dist

def search(q,n,Dmax):
    s=n-1
    best=10**9; barg=None
    for D in range(2,Dmax+1):
        # delta=a/D, eps=b/D; try grid with fixed D; delta in 1..D-1 (delta>0), eps in 0..D-1; for speed restrict grid
        for a in range(1,D):
            delta=F(a,D)
            # sample eps grid bounded <1
            import itertools
            rng=range(0,D)
            if s==2: it=itertools.product(rng,repeat=s)
            elif s==3: it=itertools.product(rng,repeat=s)
            else: continue
            for bb in it:
                eps=[F(b,D) for b in bb]
                v,d=exact_all1(q,n,delta,eps)
                if v<best:
                    best=v; barg=(delta,eps,dict(d))
    return best,barg

if __name__=='__main__':
    for q,n in [(11,4),(10,4),(12,4),(10,3),(11,3)]:
        if n==4:
            best,barg=search(q,n,25)
            print('q,n',q,n,'best',best,'formula',n-comb(n+q-2,q-1),'at',barg[:2] if barg else None)
            if barg: print(' dist',sorted(barg[2].items()))
