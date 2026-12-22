import itertools
from fractions import Fraction
from math import comb, ceil, floor
from code.ns import Phi

def K_q(q,n):
    return n*(n-1)*(q-1) - Phi(q,n)

def multiset_dist(b):
    maxr=7; maxS=35
    dp={(0,0):1}
    for u in range(1,6):
        bu=b[u]
        if bu==0: continue
        ndp={}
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

def LB_interval(q,p,lam,mu):
    """Safe lower bound for alpha in [lam,mu), rho>=0. Multiset feasibility uses t_min<=7 for some alpha."""
    n=sum(p[1:q])
    b=[0]*(q)
    b[1]=p[1]-1
    for u in range(2,q): b[u]=p[u]
    Lp=sum((j-1)*p[j] for j in range(1,q))
    dist=multiset_dist(b)
    total=Fraction(K_q(q,n)) - n*Lp
    for (r,S),cnt in dist.items():
        if r<2: continue
        # t_min(alpha)=floor(S + n1/m - (r-n1-1)alpha) ignoring n1/m safe: floor(S -(r-n1-1)alpha)
        # need min over alpha in [lam,mu) <= q-1? feasible if t_min<=7 (since level<=7)
        # coefficient c1=-(r-1) <=? n1=0 worst? Actually t_min increases with n1; safe lower for t_min use n1=0: floor(S-(r-1)alpha)
        c1=-(r-1)
        tmin_at = min(floor(S+c1*lam), floor(S+c1*mu))  # decreasing in alpha -> min at mu (lam<mu); floor(S-(r-1)mu)
        # but floor monotone; if S-(r-1)mu <1 then tmin<=...; feasibility tmin<=7
        if S - (r-1)*mu > 8:  # then floor >=? if S-(r-1)mu >=8 then tmin>=8 for all alpha? decreasing so min at mu; if >8 exclude
            pass
        tmin_safe=floor(S - (r-1)*mu)  # minimum over alpha (at mu); but n1/m omitted: actual t_min >= this
        if tmin_safe > q:  # impossible for all alpha
            continue
        # upper level t_max at lam (decreasing in alpha, max at lam); cap q
        tmax=ceil(S+r - (r-1)*lam)-1
        tmax=min(q,tmax)
        # c decreasing in level; lower bound c >= c(tmax)
        c=Fraction(q*(n-1)-n*tmax)
        if c<0:
            total += cnt*c
    return total

if __name__=="__main__":
    q=7
    bps=breakpoints(q)
    worst=[]
    for n in range(2,11):
        def comps(total, parts, prefix=[]):
            if parts==1:
                yield prefix+[total]; return
            for v in range(0,total+1):
                yield from comps(total-v,parts-1,prefix+[v])
        for comp in comps(n,5):
            if comp[0]<1: continue
            p=[0]+comp+[0]
            for lam,mu in zip(bps,bps[1:]):
                lb=LB_interval(q,p,lam,mu)
                if lb<0:
                    worst.append((float(lb),n,tuple(comp),str(lam),str(mu)))
    worst.sort()
    print("negative cases:",len(worst))
    for w in worst[:30]: print(w)
