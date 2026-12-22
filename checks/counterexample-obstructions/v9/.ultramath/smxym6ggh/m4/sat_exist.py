#!/usr/bin/env python3
"""Existential-primitive-profile carry-form Kunz SAT encoding.

For a fixed (m,q,rho,level_multiset,n,p_q=1) with fixed alpha_1 (hence p1),
this encodes existence of *some* primitive profile p_j (j=2..q-1) summing
to n-1-alpha_1 and p_q=1, instead of enumerating every profile allocation.
Exact integer CNF via pysat/cadical.
"""
from collections import Counter
import sat_realise as sr

def build_cnf_exist(m, q, rho, lm, n, pq=1, enforce_prim=True):
    rstar, eps = sr.rho_params(m, rho)
    levels = sorted(lm)
    if sum(lm.values()) != m-1:
        raise ValueError('level counts sum')
    p1ap = lm.get(1,0)
    rem = n - (p1ap + 1)   # p1 = p1ap + 1 (m)
    cnf = sr.CNF()
    X = {}; dom = {}
    for r in range(1, m):
        minlev = 1 + eps[r]
        dom[r] = [v for v in levels if minlev <= v <= q]
        if r == rstar:
            dom[r] = [v for v in dom[r] if v == q]
        if not dom[r]:
            return None
        for v in dom[r]:
            X[(r,v)] = cnf.newvar()
        lits = [X[(r,v)] for v in dom[r]]
        cnf.at_least(lits,1); cnf.at_most(lits,1)
    # exact level multiplicities
    for v in levels:
        lits = [X[(r,v)] for r in range(1,m) if (r,v) in X]
        if len(lits) < lm[v]:
            return None
        cnf.exactly(lits, lm[v])
    # Carry-form Kunz inequalities
    for r in range(1,m):
        for s in range(r,m):
            t = (r+s)%m
            if t == 0: continue
            kap = sr.kappa(r,s,eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r==s and u!=v: continue
                    for w in dom[t]:
                        if w > u+v+kap:
                            lits=[-X[(r,u)]]
                            if s!=r: lits.append(-X[(s,v)])
                            lits.append(-X[(t,w)])
                            cnf.add(lits)
    if not enforce_prim:
        return cnf, X, dom, rstar, eps
    # Dec[t]: decomposable iff some equality representation
    Dec = {t: cnf.newvar() for t in range(1,m)}
    terms_for = {t: [] for t in range(1,m)}
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0: continue
            kap=sr.kappa(r,s,eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r==s and u!=v: continue
                    w=u+v+kap
                    if w not in dom[t]: continue
                    lits=[X[(r,u)]]
                    if s!=r: lits.append(X[(s,v)])
                    if t!=r and t!=s: lits.append(X[(t,w)])
                    seen=set(); conj=[]
                    for lit in lits:
                        if lit not in seen:
                            seen.add(lit); conj.append(lit)
                    T=cnf.newvar(); terms_for[t].append(T)
                    for lit in conj: cnf.add([-T,lit])
                    cnf.add([-lit for lit in conj]+[T])
                    cnf.add([-T,Dec[t]])
    for t in range(1,m):
        cnf.add([-Dec[t]]+terms_for[t])
    # Z[r,v] <-> X[r,v] & -Dec[r]
    Z={}
    for r in range(1,m):
        for v in dom[r]:
            z=cnf.newvar(); Z[(r,v)]=z; x=X[(r,v)]
            cnf.add([-z,x]); cnf.add([-z,-Dec[r]]); cnf.add([z,-x,Dec[r]])
    # Primitive totals: p1ap level1 are primitive + m (not in Apéry)
    # levels 2..q-1 primitive count = rem; level q primitive count = pq.
    midlits = [Z[(r,v)] for r in range(1,m) for v in dom[r] if 2 <= v <= q-1]
    qlits = [Z[(r,v)] for r in range(1,m) for v in dom[r] if v == q]
    if rem < 0 or rem > len(midlits): return None
    cnf.exactly(midlits, rem)
    if pq < 0 or pq > len(qlits): return None
    cnf.exactly(qlits, pq)
    return cnf, X, dom, rstar, eps
