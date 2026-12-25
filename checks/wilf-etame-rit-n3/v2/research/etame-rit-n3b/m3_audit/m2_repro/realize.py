#!/usr/bin/env python3
"""Exact realization test: is a 3-var residue-injective divset X with |X1|=3
a full divset model of an e=4 numerical semigroup?"""
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from fractions import Fraction

def constraints_for_lift(X, phi, m):
    """Build exact integer constraints on k=(k1,k2,k3) for W_i=a_i+m*k_i.
    Returns (A, b, meta) where A k <= b must hold.
    For w unit: strict inequality U(w) < U(u)+U(v) => d.W <= -1 => d.k <= floor((-1-d.a)/m).
    Otherwise nonstrict d.W <=0 => d.k <= floor(-d.a/m)."""
    Xl=list(X)
    a=[phi[i]%m for i in range(3)]
    res_inv={}
    for u in Xl:
        val=sum(phi[i]*u[i] for i in range(3))%m
        assert val not in res_inv
        res_inv[val]=u
    assert len(res_inv)==m, 'phi not bijective'
    units={(1,0,0),(0,1,0),(0,0,1)}
    A=[]; b=[]; info=[]
    for i,u in enumerate(Xl):
        if not any(u): continue
        for v in Xl[i:]:
            if not any(v): continue
            pu=sum(phi[t]*u[t] for t in range(3))%m
            pv=sum(phi[t]*v[t] for t in range(3))%m
            w=res_inv[(pu+pv)%m]
            d=tuple(w[t]-u[t]-v[t] for t in range(3))
            da=sum(d[t]*a[t] for t in range(3))
            strict = (w in units)  # u,v nonzero so u+v cannot equal unit
            rhs=((-1 if strict else 0)-da)//m
            if all(x==0 for x in d):
                if strict:  # impossible: 0 <= -1
                    return None, None, ('trivial_infeasible',u,v,w)
                continue
            A.append(list(d)); b.append(rhs); info.append((u,v,w,strict,da,rhs))
    return A,b,info

def lift_feasible(X, phi, m, return_k=False):
    A,b,info=constraints_for_lift(X,phi,m)
    if A is None:
        return (False,None) if return_k else False
    if not A:
        k=(1,1,1)
        return (True,k) if return_k else True
    A_arr=np.array(A,dtype=float); b_arr=np.array(b,dtype=float)
    res=milp(c=np.zeros(3), integrality=np.ones(3), bounds=Bounds(np.ones(3), np.full(3,np.inf)),
             constraints=LinearConstraint(A_arr, -np.inf, b_arr), options={'presolve':True})
    if res.success and res.x is not None:
        k=tuple(int(round(x)) for x in res.x)
        # exact verification
        for row,bb in zip(A,b):
            if sum(row[t]*k[t] for t in range(3)) > bb:
                k=None; break
        if k is not None:
            return (True,k) if return_k else True
    return (False,None) if return_k else False
