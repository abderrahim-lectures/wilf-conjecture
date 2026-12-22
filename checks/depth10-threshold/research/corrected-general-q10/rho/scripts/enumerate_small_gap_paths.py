#!/usr/bin/env python3
"""Enumerate concentrated Boolean band paths with strong_gap in [lo,hi].
Active rows 2..R initial segment, a_2<=...<=a_R, 1<=a_r<=min(r,q+1-r).
Uses suffix DP for pruning."""
from math import comb
import sys

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def suffix_min(q,n,r,aprev):
    """min additional weight from rows r..R (can stop) given previous a=aprev (0 if none)."""
    # DP backward: state (r, aprev); either stop (0) or choose a in [max(1,aprev), mx]
    from functools import lru_cache
    @lru_cache(None)
    def f(r,ap):
        if r>q: return 0
        mx=min(r,q+1-r)
        if mx<1: return 0
        best=0  # stop
        for a in range(max(1,ap),mx+1):
            j=r+a-1
            w=(n*(q-j)-q)*B(n,r)
            v=w+f(r+1,a)
            if v<best: best=v
        return best
    return f(r,aprev)

def enum_paths(q,n,lo,hi,limit=100000):
    K0=K(q,n)
    # precompute suffix min table
    from functools import lru_cache
    @lru_cache(None)
    def f(r,ap):
        if r>q: return 0
        mx=min(r,q+1-r)
        if mx<1: return 0
        best=0
        for a in range(max(1,ap),mx+1):
            j=r+a-1
            w=(n*(q-j)-q)*B(n,r)
            v=w+f(r+1,a)
            if v<best: best=v
        return best
    out=[]
    # empty path
    if lo<=K0<=hi: out.append((K0,()))
    def dfs(r,ap,val,path):
        if len(out)>=limit: return
        # option stop here
        if path:
            tot=K0+val
            if lo<=tot<=hi: out.append((tot,path))
        if r>q: return
        mx=min(r,q+1-r)
        if mx<1: return
        for a in range(max(1,ap),mx+1):
            j=r+a-1
            w=(n*(q-j)-q)*B(n,r)
            # lower bound on total from this choice
            lb=K0+val+w+f(r+1,a)
            # also upper bound? if lb>hi, skip; if lb in range could still need enumerate
            if lb>hi: continue
            dfs(r+1,a,val+w,path+(a,))
    # start row2
    mx2=min(2,q-1)
    for a in range(1,mx2+1):
        j=2+a-1
        w=(n*(q-j)-q)*B(n,2)
        if K0+w+f(3,a)<=hi:
            dfs(3,a,w,(a,))
    return out

if __name__=='__main__':
    lo,hi=-277,-1
    for n in range(3,9):
        for q in range(max(10,n),36):
            ps=enum_paths(q,n,lo,hi,limit=5000)
            if ps:
                print(f"n={n} q={q} count={len(ps)} min={min(g for g,p in ps)} max={max(g for g,p in ps)}")
                for g,p in ps[:5]: print("   ",g,p)
