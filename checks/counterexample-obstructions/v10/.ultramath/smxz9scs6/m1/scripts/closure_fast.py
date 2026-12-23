#!/usr/bin/env python3
"""Lean exact regional level-closure + reflection CNF builder (q=9)."""
from collections import Counter
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

class LeanCNF:
    __slots__=('nv','clauses')
    def __init__(self): self.nv=0; self.clauses=[]
    def newvar(self): self.nv+=1; return self.nv

# cache geometry per (m,rho): list of (r,s,t,kap) for t!=0, t!=r,s
_paircache={}
def get_pairs(m,rho):
    key=(m,rho)
    if key in _paircache: return _paircache[key]
    rstar=m-1-rho
    out=[]
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0 or t==r or t==s: continue
            if r<=rstar and s<=rstar:
                if r+s<=rstar: kap=0; kind='LL0'
                else: kap=1; kind='LL1'
            elif r>rstar and s>rstar:
                a=r-rstar; b=s-rstar
                if a+b<=rho+1: kap=-1; kind='HH1'
                else: kap=0; kind='HH0'
            else:
                kap=0; kind='LH'
            out.append((r,s,t,kap,kind))
    _paircache[key]=out
    return out

def rho_params(m,rho):
    rstar=m-1-rho
    eps=[0]*m
    for r in range(rstar+1,m): eps[r]=1
    return rstar,eps

def build_regional_reflect_lean(m,rho,lm,q=9,reflection=True,kinds=None):
    rstar,eps=rho_params(m,rho)
    levels=sorted(lm)
    cnf=LeanCNF()
    X={}
    dom={}
    for r in range(1,m):
        dr=[v for v in levels if 1+eps[r]<=v<=q]
        if r==rstar: dr=[v for v in dr if v==q]
        if not dr: return None
        dom[r]=dr
        for v in dr: X[(r,v)]=cnf.newvar()
        lits=[X[(r,v)] for v in dr]
        # exactly one: at least one + pairwise at most
        cnf.clauses.append(lits)
        L=len(lits)
        for i in range(L):
            xi=lits[i]
            for j in range(i+1,L):
                cnf.clauses.append([-xi,-lits[j]])
    # exact multiplicities per level
    for v in levels:
        lits=[X[(r,v)] for r in range(1,m) if (r,v) in X]
        need=lm[v]
        if need<0 or need>len(lits): return None
        if need==0:
            for lit in lits: cnf.clauses.append([-lit])
        elif need==len(lits):
            for lit in lits: cnf.clauses.append([lit])
        else:
            if need < len(lits):
                enc=CardEnc.atmost(lits=lits,bound=need,top_id=cnf.nv,encoding=EncType.seqcounter)
                cnf.nv=enc.nv; cnf.clauses.extend(enc.clauses)
            if need>0:
                enc=CardEnc.atleast(lits=lits,bound=need,top_id=cnf.nv,encoding=EncType.seqcounter)
                cnf.nv=enc.nv; cnf.clauses.extend(enc.clauses)
    # Kunz regional closure constraints via one clause per (u,v):
    # if l_r=u and l_s=v then l_t <= u+v+kap, i.e. OR_{w<=B} X(t,w)
    # precompute for each t sorted dom and positive lits <=B
    doms_sorted={r:sorted(dom[r]) for r in range(1,m)}
    # only pairs t!=r,s from cache
    for r,s,t,kap,kind in get_pairs(m,rho):
        if kinds is not None and kind not in kinds: continue
        dr=dom[r]; ds=dom[s]; dt=doms_sorted[t]
        # precompute prefix positive lits per B value on demand
        cacheB={}
        for i,u in enumerate(dr):
            xu=X[(r,u)]
            if r==s:
                vs=ds[i:]  # u<=v only
            else:
                vs=ds
            for v in vs:
                B=u+v+kap
                if B>=dt[-1]: continue
                pos=cacheB.get(B)
                if pos is None:
                    pos=[X[(t,w)] for w in dt if w<=B]
                    cacheB[B]=pos
                if r==s and u==v:
                    cl=[-xu]+pos
                else:
                    cl=[-xu,-X[(s,v)]]+pos
                cnf.clauses.append(cl)
    if reflection:
        # l_r + l_rp >= need for r,rp=(rstar-r) mod m, pairs once
        seen=set()
        for r in range(1,m):
            if r==rstar: continue
            rp=(rstar-r)%m
            if rp==0: continue
            key=(r,rp) if r<rp else (rp,r)
            if key in seen: continue
            seen.add(key)
            need=q if (r<=rstar and rp<=rstar) else q+1
            for u in dom[r]:
                for v in dom[rp]:
                    if u+v<need:
                        if r==rp and u==v:
                            cnf.clauses.append([-X[(r,u)]])
                        else:
                            cnf.clauses.append([-X[(r,u)],-X[(rp,v)]])
    return cnf

def solve_lean(cnf,solver_name='cadical195'):
    with Solver(name=solver_name,bootstrap_with=cnf.clauses) as s:
        return s.solve()
