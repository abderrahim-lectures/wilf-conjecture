"""Generic combinatorial model for two-cluster semigroups (all multiset sums
of generators distinct).  Type (k,r,s): k copies of m, r level-1 extras,
s level-2 generators; number of multisets = C(a+r-1,r)*C(b+s-1,s)."""
from math import comb
from functools import lru_cache

@lru_cache(maxsize=None)
def ms(a,r):
    if r==0: return 1
    if a==0: return 0
    return comb(a+r-1,r)

def type_counts(q,den,l1,l2,a,b):
    """dict base -> (count_all, count_size_ge2)"""
    out={}
    for k in range(0,q+2):
        for r in range(0,q+2-k):
            for s in range(0,q+2-k-r):
                base=den*k+l1*r+l2*s
                if base//den <= q:
                    c=ms(a,r)*ms(b,s)
                    if c:
                        ge2 = c if (k+r+s)>=2 else 0
                        # size 1 types: (k=1,r=s=0) count 1 (the generator m); (0,1,0) count a; (0,0,1) count b
                        out[base]=(out.get(base,(0,0))[0]+c, out.get(base,(0,0))[1]+ge2)
    return out

def generic_invariants(q,den,l1,l2,a,b):
    tc=type_counts(q,den,l1,l2,a,b)
    ell=sum(c for base,(c,ge2) in tc.items() if base//den <= q-1)
    # d_q = number of elements in I_q that are sums of >=2 generators (generic distinct)
    dq=sum(ge2 for base,(c,ge2) in tc.items() if base//den == q)
    n=1+a+b
    W0=n*ell - q*dq
    return dict(ell=ell,dq=dq,n=n,W0=W0)
