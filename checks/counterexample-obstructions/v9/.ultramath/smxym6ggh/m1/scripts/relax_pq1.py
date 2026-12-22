#!/usr/bin/env python3
"""Cheaper sound relaxation: level multiplicities + Kunz + p_q=1 top-level primitive condition only.

Drops the below-top primitive count n.  Necessary for any realising semigroup at fixed (hit,rho).
"""
import sys, os
HERE=os.path.dirname(os.path.abspath(__file__))
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, REPO+'/.ultramath/smxy17dm3/m2')
sys.path.insert(0, HERE)
import sat_realise as sr
from collections import Counter

def build_pq1_relax(m, rho, lm, q=9):
    rstar, eps = sr.rho_params(m, rho)
    cnf=sr.CNF(); X={}; dom={}; levels=sorted(lm)
    for r in range(1,m):
        dom[r]=[v for v in levels if 1+eps[r]<=v<=q]
        if r==rstar: dom[r]=[v for v in dom[r] if v==q]
        if not dom[r]: return None
        for v in dom[r]: X[(r,v)]=cnf.newvar()
        cnf.at_least([X[(r,v)] for v in dom[r]],1)
        cnf.at_most([X[(r,v)] for v in dom[r]],1)
    for v in levels:
        lits=[X[(r,v)] for r in range(1,m) if (r,v) in X]
        if len(lits)<lm[v]: return None
        cnf.exactly(lits,lm[v])
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0: continue
            kap=sr.kappa(r,s,eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r==s and u!=v: continue
                    for w in dom[t]:
                        if w>u+v+kap:
                            lits=[-X[(r,u)]]
                            if s!=r: lits.append(-X[(s,v)])
                            lits.append(-X[(t,w)])
                            cnf.add(lits)
    # top-level decomposition: Dec_t <-> exists pair with level equation = q and both source levels etc.
    # only consider terms where u+v+kap == q and w==q in dom[t]
    Dec={t:cnf.newvar() for t in range(1,m)}
    terms={t:[] for t in range(1,m)}
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0: continue
            kap=sr.kappa(r,s,eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r==s and u!=v: continue
                    if u+v+kap != q: continue
                    if q not in dom[t]: continue
                    lits=[X[(r,u)]]
                    if s!=r: lits.append(X[(s,v)])
                    if t!=r and t!=s: lits.append(X[(t,q)])
                    seen=set(); conj=[]
                    for lit in lits:
                        if lit not in seen: seen.add(lit); conj.append(lit)
                    T=cnf.newvar(); terms[t].append(T)
                    for lit in conj: cnf.add([-T,lit])
                    cnf.add([-lit for lit in conj]+[T])
                    cnf.add([-T,Dec[t]])
    for t in range(1,m):
        cnf.add([-Dec[t]]+terms[t])
    # exactly one top-level non-decomposable primitive: Z9_t <-> X(t,q) & -Dec(t); sum=1
    Z9=[]
    for r in range(1,m):
        if q not in dom[r]: continue
        z=cnf.newvar(); x=X[(r,q)]
        cnf.add([-z,x]); cnf.add([-z,-Dec[r]]); cnf.add([z,-x,Dec[r]])
        Z9.append(z)
    if len(Z9)<1: return None
    cnf.exactly(Z9,1)
    return cnf
