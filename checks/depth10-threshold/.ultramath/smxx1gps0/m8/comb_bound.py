from math import comb
from functools import lru_cache

def bound_val(q,n,w):
    # w: list of s=n-1 positive ints (levels-1)
    s=len(w); L=sum(w)
    tot=n*(n-1)*(q-1)-n*L
    # enumerate multisets of size>=2 via recursion; count multiplicity 1 per multiset type (not weighted by type capacity)
    # for each multiset type with weight W, add min(0, n(q-1-W)-q)
    # Use generating function: number of multisets of size r with sum W; but iterate partitions via recursion over s types
    # recursion over multiplicity vector nu; prune W where coefficient nonnegative? Just enumerate up to size q maybe.
    from itertools import product
    def rec(idx, r, W, numtypes):
        nonlocal tot
        if idx==s:
            if r>=2:
                c=n*(q-1-W)-q
                if c<0: tot+=c
            return
        maxnu = q+2  # if W huge, coefficient more negative? c=n(q-1-W)-q -> more negative for larger W! Wait negative contributions grow linearly with W; but multiset W large corresponds sums beyond conductor? Our j≥W+1 > q then element not counted because j≤q required! We forgot j≤q constraint: min(0,c_{min(q,1+W)})? Actually if j≥W+1>q, then no valid level ≤q? But j could be ≤q only if W+1≤q? Since j≥1+W; if 1+W>q then no contribution (element not Apéry in X_q? It could still have level q if lower bound >q impossible). So require W≤q-1. Right!
        for nu in range(0, q+2):
            W2=W+nu*w[idx]; r2=r+nu
            if W2> q-1: break
            rec(idx+1, r2, W2, numtypes)
    rec(0,0,0,0)
    return tot

def target(q,n):
    return n - comb(n+q-2,q-1)

if __name__=='__main__':
    for q,n in [(10,3),(10,4),(11,4),(10,5)]:
        s=n-1
        best=10**9; bw=None
        import itertools
        rng=range(1,q)
        # for s<=3 brute; s=4 restrict small
        if s<=3:
            for w in itertools.product(rng, repeat=s):
                v=bound_val(q,n,list(w))
                if v<best: best=v; bw=w
        else:
            for w in itertools.product(range(1,5), repeat=s):
                v=bound_val(q,n,list(w))
                if v<best: best=v; bw=w
        print('q,n',q,n,'best',best,'target',target(q,n),'at',bw)
