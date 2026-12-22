import itertools
from fractions import Fraction
from math import comb, ceil, floor
from code.ns import Phi

def K_q(q,n):
    return n*(n-1)*(q-1) - Phi(q,n)

def multiset_dist(b):
    """b list index1..5 counts; return dict (r,S)->count for r=0..7"""
    # DP over types u with multiplicity b[u]: factor (1 - t z^u)^(-b)
    maxr=7; maxS=35
    dp={(0,0):1}
    for u in range(1,6):
        bu=b[u]
        if bu==0: continue
        ndp={}
        # expand each existing by n_u copies of level u: C(bu+nu-1,nu)
        for (r,S),cnt in dp.items():
            for nu in range(0,maxr-r+1):
                coef=comb(bu+nu-1,nu)
                ndp[(r+nu,S+nu*u)] = ndp.get((r+nu,S+nu*u),0)+cnt*coef
        dp=ndp
    return dp

def breakpoints(q):
    bps={Fraction(0),Fraction(1)}
    for r in range(2,q+1):
        for k in range(0,r):
            bps.add(Fraction(k,r-1))
    return sorted(bps)

def LB_profile(q,p,alpha):
    """lower bound W0-Phi with rho>=0 using multiset level generating function; alpha=Fraction."""
    n=sum(p[1:q])
    b=[0]*(q)
    b[1]=p[1]-1
    for u in range(2,q): b[u]=p[u]
    Lp=sum((j-1)*p[j] for j in range(1,q))
    dist=multiset_dist(b)
    total=Fraction(K_q(q,n)) - n*Lp
    for (r,S),cnt in dist.items():
        if r<2: continue
        tmax=ceil(Fraction(S+r) - (r-1)*alpha)-1
        tmax=min(q,tmax)
        c=Fraction(q*(n-1)-n*tmax)
        if c<0:
            total += cnt*c
    return total

if __name__=="__main__":
    q=7
    bps=breakpoints(q)
    worst=[]
    for n in range(2,11):
        # compositions p1..p5 sum n, p1>=1
        def comps(total, parts, prefix=[]):
            if parts==1:
                yield prefix+[total]; return
            for v in range(0,total+1):
                yield from comps(total-v,parts-1,prefix+[v])
        for comp in comps(n,5):
            if comp[0]<1: continue
            p=[0]+comp+[0]
            for lam in bps[:-1]:
                lb=LB_profile(q,p,lam)
                if lb<0:
                    worst.append((float(lb),n,tuple(comp),str(lam)))
    worst.sort()
    print("negative cases:",len(worst))
    for w in worst[:30]: print(w)
