import random
from math import comb
from fractions import Fraction as F

def actual_generic(q,n,w,alpha,eps):
    # w: levels-1, eps offsets in [0,1); multiset sums level = W+1+floor((r-1)*(1-alpha)+sum nu eps)
    s=n-1; L=sum(w)
    tot=n*(n-1)*(q-1)-n*L
    from itertools import product
    def rec(idx,r,W,es):
        nonlocal tot
        if idx==s:
            if r>=2:
                e=( (r-1)*(1-alpha)+es )
                j=W+1+int(e//1) if e>=0 else W+1+int(e//1)
                # floor
                j=W+1+ (e.numerator//e.denominator)
                if j<=q:
                    tot += n*(q-j)-q
            return
        nu=0
        while W+nu*w[idx] <= q-1+ (q): # generous
            rec(idx+1,r+nu,W+nu*w[idx],es+nu*eps[idx])
            nu+=1
            if r+nu>2*q: break
    rec(0,0,0,F(0))
    return tot

def B0_val(q,n,w):
    s=n-1; L=sum(w)
    tot=n*(n-1)*(q-1)-n*L
    def rec(idx, r, W):
        nonlocal tot
        if idx==s:
            if r>=2 and W<=q-1:
                tot += n*(q-(W+1))-q
            return
        nu=0
        while W+nu*w[idx]<=q-1:
            rec(idx+1, r+nu, W+nu*w[idx]); nu+=1
    rec(0,0,0)
    return tot

if __name__=='__main__':
    random.seed(1)
    bad=0
    for q in [8,10]:
        for n in [3,4]:
            s=n-1
            for trial in range(300):
                w=[random.randint(1,3) for _ in range(s)]
                if all(x==1 for x in w): continue
                # random rational alpha, eps with small denom
                den=random.choice([3,4,5,6,7,10])
                alpha=F(random.randint(0,den-1),den)
                eps=[F(random.randint(0,den-1),den) for _ in range(s)]
                # level1 constraint: if w_i==0 eps_i>alpha; here w>=1 none
                a=actual_generic(q,n,w,alpha,eps)
                b=B0_val(q,n,w)
                if a<b:
                    bad+=1
                    print('BAD',q,n,w,alpha,eps,a,b); break
    print('bad',bad)
