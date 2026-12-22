#!/usr/bin/env python3
"""Search generic q=9 p_q=1 semigroups satisfying minimal-depth necessary conditions."""
import sys
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0,REPO+'/.ultramath/smxy17dm3/m2')
import sat_realise as sr
from collections import Counter
from pysat.solvers import Solver

def build_generic(m,q,rho,min_n=5,require_minimal=True):
    rstar,eps=sr.rho_params(m,rho)
    cnf=sr.CNF(); X={}; dom={}
    for r in range(1,m):
        dom[r]=list(range(1+eps[r],q+1))
        if r==rstar: dom[r]=[q]
        for v in dom[r]: X[(r,v)]=cnf.newvar()
        cnf.at_least([X[(r,v)] for v in dom[r]],1); cnf.at_most([X[(r,v)] for v in dom[r]],1)
    # Kunz inequalities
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
    # Dec
    Dec={t:cnf.newvar() for t in range(1,m)}; terms={t:[] for t in range(1,m)}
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
                        if lit not in seen: seen.add(lit); conj.append(lit)
                    T=cnf.newvar(); terms[t].append(T)
                    for lit in conj: cnf.add([-T,lit])
                    cnf.add([-lit for lit in conj]+[T])
                    cnf.add([-T,Dec[t]])
    for t in range(1,m):
        cnf.add([-Dec[t]]+terms[t])
    Z={}
    for r in range(1,m):
        for v in dom[r]:
            z=cnf.newvar(); Z[(r,v)]=z; x=X[(r,v)]
            cnf.add([-z,x]); cnf.add([-z,-Dec[r]]); cnf.add([z,-x,Dec[r]])
    # p_q = 1: exactly one Z at level q
    cnf.exactly([Z[(r,q)] for r in range(1,m) if (r,q) in Z],1)
    # n = 1 + #Z below q (m itself is level1 primitive, included in n)
    below=[Z[(r,v)] for r in range(1,m) for v in dom[r] if v<q]
    # n>=min_n  => below >= min_n-1
    cnf.at_least(below, min_n-1)
    # n<=h+1 automatic? h=# r with l_r<q = # below-level residues = count of X with v<q. And below<=count; n=1+below <= count+1=h+1 automatic.
    # 3e<m: e=1+n=2+below => 3(2+below)<m => below <= floor((m-1)/3)-2
    maxbelow=(m-1)//3 - 2
    if maxbelow<min_n-1: return None
    cnf.at_most(below,maxbelow)
    return cnf,X,dom,rstar,eps,Z

def decode(model,X,dom,m,q):
    pos=set(x for x in model if x>0)
    lev={}; 
    for r in range(1,m):
        hits=[v for v in dom[r] if X[(r,v)] in pos]
        assert len(hits)==1,(r,hits)
        lev[r]=hits[0]
    lev[0]=0
    return lev

if __name__=='__main__':
    q=9
    found=[]
    for m in range(20,36):
        for rho in range(0,m-1):
            built=build_generic(m,q,rho,min_n=5)
            if built is None: continue
            cnf,X,dom,rstar,eps,Z=built
            with Solver(name='cadical195',bootstrap_with=cnf.clauses) as s:
                sat=s.solve(); mod=s.get_model() if sat else None
            if sat:
                lev=decode(mod,X,dom,m,q)
                chk=sr.check_semigroup(m,q,rho,lev)
                prim=chk['prim_by_level']; n=1+sum(v for j,v in prim.items() if j<q)
                e=n+1
                # compute delta ell
                x=chk['x']; w=[r+m*x[r] for r in range(m)]; c=max(w)-m+1
                # ell = number S in [0,c): from levels count
                # compute ell by summing over l? use formula ell=sum_r l_r? ell=qm - sum x? earlier ell=qm - sum l? check
                ell=sum(lev[r] for r in range(1,m))+q-(m-1)*q # wrong; use direct formula from x: c - genus
                genus=sum(x)
                ell=c-genus
                Delta=ell-q
                W=e*ell-c
                found.append((m,rho,n,e,Delta,W,prim))
                print('SAT m',m,'rho',rho,'n',n,'e',e,'Delta',Delta,'W',W,'prim',dict(prim))
                break
        if found and found[-1][0]==m: continue
    print('total m with solution',len(set(f[0] for f in found)))
