from math import comb
from functools import lru_cache
import sympy as sp

def feasible_arrays(q):
    # row r=2..q has length W=q+1-r; cutoff s in 0..W (#zeros then ones)
    # condition s_r >= min(p,W)? derived; better directly generate rows and check pointwise to avoid error.
    rows=[]
    def gen_rows(W):
        for s in range(W+1):
            yield tuple([0]*s+[1]*(W-s))
    res=[]
    def rec(r,prev,acc):
        if r>q:
            res.append(tuple(acc)); return
        W=q+1-r
        for row in gen_rows(W):
            if prev is not None and any(row[w]>prev[w] for w in range(W)): continue
            acc.append(row); rec(r+1,row,acc); acc.pop()
    rec(2,None,[])
    return res

def F_poly_expr(q,arr,n):
    def lam(r,w):
        if w<=0: return 0
        W=q+1-r
        if w>W: return 0
        return arr[r-2][w-1]
    alphaq=0; Cvar=0
    for r in range(2,q+1):
        W=q+1-r; Br=comb(n+r-2,r)
        alphaq += Br*(lam(r,W)-lam(r,W-1))
        if r<=q-1: Cvar += Br*lam(r,W-1)
    return q*alphaq-(n-1)*(n+Cvar)-comb(n+q-3,q-1)

for q in range(4,13):
    arrs=feasible_arrays(q)
    # evaluate F for n=2..q+5
    maxF={n:max(F_poly_expr(q,a,n) for a in arrs) for n in range(2,q+5)}
    first_nonpos=None
    for n in range(2,q+5):
        if maxF[n]<=0: first_nonpos=n; break
    print('q',q,'feasible',len(arrs),'maxF n=2..', [ (n,maxF[n]) for n in range(2,min(q+4,12))], 'first<=0',first_nonpos)
