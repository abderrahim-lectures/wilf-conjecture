import random, itertools, math
from math import comb

def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def multiset_term(levels, xs, alpha, q, n, include_mult=True):
    # levels, xs lists of B elements (n-1)
    k=len(levels)
    total=0
    # enumerate count vectors over k elements with sum r 2..q (multisets)
    def rec(idx, rem, cnts):
        nonlocal total
        if idx==k-1:
            cnts[idx]=rem
            r=sum(cnts)
            if 2<=r<=q:
                S=sum(cnts[i]*levels[i] for i in range(k))
                X=sum(cnts[i]*xs[i] for i in range(k))
                j=math.floor(S - (r-1)*alpha + X + 1e-12)  # X=sum x_i? careful x_i=δ_i/m, sum = X
                if j<=q:
                    cj=n*(q-j)-q
                    if cj<0:
                        # multiplicity: number of multisets with these counts from k distinct elements?
                        # actual B elements are distinct; multiset of elements: if count vector cnt over
                        # distinct elements, number of multisets of values =1 (elements distinct values)
                        # Wait we sum over multisets of the set B of size n-1; count vectors over labeled
                        # elements exactly enumerate multisets (each once), not multiplied.
                        # That's what rec does: one per count vector. Good.
                        total+=cj
            return
        for v in range(rem+1):
            cnts[idx]=v
            rec(idx+1, rem-v, cnts)
    # need total r variable: recurse over all r 2..q
    for r in range(2,q+1):
        cnts=[0]*k
        def rec2(idx, rem):
            nonlocal total
            if idx==k-1:
                cnts[idx]=rem
                S=sum(cnts[i]*levels[i] for i in range(k))
                X=sum(cnts[i]*xs[i] for i in range(k))
                j=math.floor(S - (r-1)*alpha + X + 1e-12)
                if j<=q:
                    cj=n*(q-j)-q
                    if cj<0: total+=cj
                return
            for v in range(rem+1):
                cnts[idx]=v
                rec2(idx+1, rem-v)
        rec2(0,r)
    return total

def LB(levels,xs,alpha,q,n,rho=0):
    Lp=sum(u-1 for u in levels)
    return K(q,n)+rho-n*Lp+multiset_term(levels,xs,alpha,q,n)

if __name__=="__main__":
    q=7
    random.seed(0)
    for n in range(2,7):
        best=1e18; bestarg=None
        k=n-1
        # random levels in 1..q-1, alpha, xs; level1 constraint x>=alpha
        for it in range(5000):
            levels=[random.randint(1,5) for _ in range(k)]
            alpha=random.random()*0.999
            xs=[random.uniform(alpha if levels[i]==1 else 0,0.999999) for i in range(k)]
            # rho=0 worst
            val=LB(levels,xs,alpha,q,n,0)
            if val<best: best=val; bestarg=(levels,xs,alpha)
        print("n",n,"best LB",best,bestarg,flush=True)
