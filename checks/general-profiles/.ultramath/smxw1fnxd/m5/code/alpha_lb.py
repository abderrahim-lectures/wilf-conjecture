import itertools
from fractions import Fraction
from math import comb, floor, ceil
from code.ns import Phi, Bfun
from code.multiset_bound2 import breakpoints

def K_q(q,n): return n*(n-1)*(q-1)-Phi(q,n)

def jmax_r(r,b,alpha,q):
    """max possible target level for exact r-sums over support types, relaxed safe bounds."""
    supp=[u for u in range(1,q) if b[u]>0]
    best=None
    for cu in itertools.combinations_with_replacement(supp,r):
        S=sum(cu); n1=cu.count(1)
        # t_min exact-relaxed: floor(S + n1/m + (n1+1-r)alpha) safe without n1/m: floor(S+(n1+1-r)alpha)
        # feasibility t_min<=q: use upper bound on t_min? actual t_min >= safe floor; type could be dead if safe floor>q; if safe floor<=q maybe live.
        tmin=floor(S+(n1+1-r)*alpha)
        if tmin>q: continue
        # t_max safe = ceil(S+r-(r-1)alpha)-1
        tmax=ceil(S+r-(r-1)*alpha)-1
        tmax=min(q,tmax)
        if tmax<1: continue
        if best is None or tmax>best: best=tmax
    return best

def LB(q,p,alpha):
    n=sum(p[1:q])
    b=[0]*(q); b[1]=p[1]-1
    for u in range(2,q): b[u]=p[u]
    Lp=sum((j-1)*p[j] for j in range(1,q))
    val=Fraction(K_q(q,n)) - n*Lp + alpha*n
    for r in range(2,q+1):
        jm=jmax_r(r,b,alpha,q)
        if jm is None: continue
        c=Fraction(q*(n-1)-n*jm)+alpha
        Br=Fraction(Bfun(n,r))
        if c<0: val += c*Br
    return val

if __name__=="__main__":
    q=7; bps=breakpoints(q)+[Fraction(k,7) for k in range(8)]+[Fraction(k,5) for k in range(6)]
    bps=sorted(set(bps))
    worst=[]
    for n in range(2,13):
        def comps(total, parts, prefix=[]):
            if parts==1:
                yield prefix+[total]; return
            for v in range(0,total+1):
                yield from comps(total-v,parts-1,prefix+[v])
        for comp in comps(n,5):
            if comp[0]<1: continue
            p=[0]+comp+[0]
            for lam in bps:
                lb=LB(q,p,lam)
                if lb<0:
                    worst.append((float(lb),n,tuple(comp),str(lam)))
    worst.sort()
    print("neg",len(worst))
    for x in worst[:30]: print(x)
