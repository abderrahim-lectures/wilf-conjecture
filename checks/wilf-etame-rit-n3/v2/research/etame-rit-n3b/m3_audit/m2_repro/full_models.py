#!/usr/bin/env python3
"""Enumerate all full divset models of a fixed e=4 numerical semigroup and their vm/margins."""
from lib import invariants_from_apery, apery_from_gens, vm_exact, graph_from_divset, divset_invariants
from functools import lru_cache
import itertools

def fiber_data(gens):
    m=min(gens); assert len(gens)==4
    w=apery_from_gens(gens)
    A=set(w)
    W=gens[1:]  # assume sorted? take the three non-m generators in given order
    # enumerate monomials u with f(u) in A and nonzero coords bounded
    maxA=max(w)
    bounds=[maxA//wi for wi in W]
    H=set()
    for a in range(bounds[0]+1):
        for b in range(bounds[1]+1):
            for c in range(bounds[2]+1):
                val=a*W[0]+b*W[1]+c*W[2]
                if val in A:
                    H.add((a,b,c))
    # verify downset
    for u in H:
        for i in range(3):
            if u[i]>0:
                v=list(u); v[i]-=1; v=tuple(v)
                assert v in H, ('H not downset',gens,u,v)
    fibers={}
    for u in H:
        val=u[0]*W[0]+u[1]*W[1]+u[2]*W[2]
        fibers.setdefault(val,[]).append(u)
    assert set(fibers)==A
    return dict(m=m,w=w,A=A,W=W,H=H,fibers=fibers)

def enumerate_full_models(gens, limit=None):
    """Yield disjoint-full-model X sets (as frozenset of monomials) for e=4 S."""
    fd=fiber_data(gens); m=fd['m']; w=fd['w']; fibers=fd['fibers']; W=fd['W']
    values=sorted(w)  # includes 0
    assert values[0]==0
    def divisors(u):
        # all proper divisors (including 0); can generate recursively
        for a in range(u[0]+1):
            for b in range(u[1]+1):
                for c in range(u[2]+1):
                    v=(a,b,c)
                    if v!=u: yield v
    # selected dict val->monomial
    selected={0:(0,0,0)}
    models=[]
    def rec(idx):
        if limit is not None and len(models)>=limit: return
        if idx==len(values):
            X=frozenset(selected.values())
            assert len(X)==m
            models.append(X); return
        val=values[idx]
        if val==0: rec(idx+1); return
        for u in fibers[val]:
            ok=True
            # every proper divisor v of u must map to a value already selected and equal v
            for v in divisors(u):
                fv=v[0]*W[0]+v[1]*W[1]+v[2]*W[2]
                if selected.get(fv)!=v:
                    ok=False;break
            if ok:
                selected[val]=u
                rec(idx+1)
                del selected[val]
    rec(1)
    return models

def models_summary(gens, limit=1000):
    fd=fiber_data(gens); m=fd['m']
    models=enumerate_full_models(gens,limit=limit)
    res=[]
    for X in models:
        dinv=divset_invariants(X)
        res.append((dinv['margin'],dinv['vm'],len(dinv['V']),len(dinv['L']),X))
    res.sort(key=lambda t:t[0])
    return fd,res
