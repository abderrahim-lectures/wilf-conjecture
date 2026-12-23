#!/usr/bin/env python3
"""Exact global and regional level-closure feasibility tests for q=9 p_q=1 formal hits.

Necessary conditions (proved in REPORT):
  Any realising numerical semigroup has level function l_r in [1,q] with
  l_{r*}=q, l_r >= 1+eps_r, exact level multiplicities, and Kunz inequalities
  l_t <= l_r + l_s + kappa(r,s), t=(r+s) mod m != 0.
Global relaxation: drop rho/eps/kappa and use l_t <= l_r+l_s+1, 1<=l_r<=q.
"""
import sys
REPO=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','..'))
sys.path.insert(0,REPO+'/.ultramath/smxy17dm3/m2')
import sat_realise as sr
from collections import Counter

def build_global(m, lm, q=9):
    cnf=sr.CNF(); X={}; dom={}; levels=sorted(lm)
    for r in range(1,m):
        dom[r]=[v for v in levels if 1<=v<=q]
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
            for u in dom[r]:
                for v in dom[s]:
                    if r==s and u!=v: continue
                    for w in dom[t]:
                        if w>u+v+1:
                            lits=[-X[(r,u)]]
                            if s!=r: lits.append(-X[(s,v)])
                            lits.append(-X[(t,w)])
                            cnf.add(lits)
    return cnf

def build_regional(m, rho, lm, q=9):
    """Exact level-only CNF for fixed (m,rho): domains with eps, r* level q, exact kappa."""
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
    return cnf

def hit_lm(h):
    m=h['m']
    lm=Counter({9-d:mu for d,mu in h['lam'].items()})
    lm[9]+=m-1-h['h']
    return lm

def solve_cnf(cnf, solver_name='cadical195'):
    from pysat.solvers import Solver
    with Solver(name=solver_name, bootstrap_with=cnf.clauses) as s:
        return s.solve()

def build_regional_reflect(m, rho, lm, q=9):
    """Regional level-closure CNF plus the exact reflection-duality constraints
    l_r + l_{r'} >= q if r,r'<=r*, else >= q+1, for r'=(r*-r) mod m,
    over nonzero pairs excluding r* (pair {0,r*} carries d_0=q,d_{r*}=0)."""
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
    # reflection duality lower bounds
    seen=set()
    for r in range(1,m):
        if r==rstar: continue
        rp=(rstar-r)%m
        if rp==0: continue  # r=rstar only (excluded)
        key=(min(r,rp),max(r,rp))
        if key in seen: continue
        seen.add(key)
        need=q if (r<=rstar and rp<=rstar) else q+1
        for u in dom[r]:
            for v in dom[rp]:
                if u+v < need:
                    lits=[-X[(r,u)]]
                    if rp!=r: lits.append(-X[(rp,v)])
                    cnf.add(lits)
    return cnf
