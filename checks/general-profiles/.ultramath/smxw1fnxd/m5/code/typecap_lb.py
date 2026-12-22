import itertools
from fractions import Fraction
from math import comb, floor, ceil
from code.ns import Phi, Bfun
from code.multiset_bound2 import breakpoints

def K_q(q,n): return n*(n-1)*(q-1)-Phi(q,n)

def types_cap(b,q):
    supp=[u for u in range(1,q) if b[u]>0]
    out=[]
    for r in range(2,q+1):
        for cu in itertools.combinations_with_replacement(supp,r):
            cap=1
            for u in set(cu):
                nu=cu.count(u)
                cap*=comb(b[u]+nu-1,nu)
            S=sum(cu); n1=cu.count(1)
            # exact rational t functions use alpha; store S,n1,r,cap
            out.append((r,S,n1,cap))
    return out

def LB_typecap(q,p,alpha,types_cache=None):
    n=sum(p[1:q])
    b=[0]*(q); b[1]=p[1]-1
    for u in range(2,q): b[u]=p[u]
    Lp=sum((j-1)*p[j] for j in range(1,q))
    types=types_cap(b,q)
    val=Fraction(K_q(q,n)) - n*Lp + alpha*n
    for (r,S,n1,cap) in types:
        c1=n1+1-r
        # t_min safe floor(S+c1*alpha) (ignoring n1/m)
        tmin=floor(S+c1*alpha)
        if tmin>q: continue
        # t_max safe ceil(S+r-(r-1)alpha)-1
        tmax=ceil(S+r-(r-1)*alpha)-1
        tmax=min(q,tmax)
        if tmax<1: continue
        c=Fraction(q*(n-1)-n*tmax)+alpha
        if c<0:
            val += c*cap
    return val

if __name__=="__main__":
    q=7; bps=breakpoints(q)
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
            for lam in bps[:-1]:
                lb=LB_typecap(q,p,lam)
                if lb<0:
                    worst.append((float(lb),n,tuple(comp),str(lam)))
    worst.sort()
    print("neg",len(worst))
    for x in worst[:25]: print(x)
