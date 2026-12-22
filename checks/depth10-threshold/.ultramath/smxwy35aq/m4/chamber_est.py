import random, math
from fractions import Fraction as F
from math import comb

def obj_single(q,u,b,lam,ys):
    # generic large-m: r copies levels, multiset counts alpha_i summing r
    n=1+b
    Lp=(u-1)*b
    const=n*(n-1)*(q-1)-n*Lp
    total=const
    # enumerate all multisets of size r from b elements (compositions of r into b parts)
    def comps(r,b):
        if b==1: yield (r,); return
        for k in range(r+1):
            for rest in comps(r-k,b-1): yield (k,)+rest
    for r in range(2,q+1):
        for ct in comps(r,b):
            # level = floor(r*u - (r-1)*lam + sum ct_i*y_i)
            v=r*u-(r-1)*lam+sum(ct[i]*ys[i] for i in range(b))
            j=math.floor(v)
            if 2<=j<=q:
                total += n*(q-j)-q
    return total

def sample_min(q,u,b,N=20000,seed=1):
    random.seed(seed)
    best=10**9; bestpt=None; vals={}
    # include rational grid maybe
    for _ in range(N):
        lam=random.random()
        ys=[random.random() for _ in range(b)]
        v=obj_single(q,u,b,lam,ys)
        if v<best: best=v; bestpt=(lam,tuple(ys))
        vals[v]=vals.get(v,0)+1
    return best,bestpt,vals

if __name__=='__main__':
    for q in [10]:
        for u in range(2,q):
            for b in [2]:
                best,pt,vals=sample_min(q,u,b,80000)
                print(f"q={q} u={u} b={b} sample_min={best} pt={pt} top={sorted(vals.items())[:5]}")
