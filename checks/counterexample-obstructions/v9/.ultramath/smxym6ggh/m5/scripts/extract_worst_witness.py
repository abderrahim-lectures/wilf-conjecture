#!/usr/bin/env python3
"""Construct an actual numerical semigroup attaining the worst sparse DP row
for t=27 (m=33, A1=1, A2=2, rest=2^10,1^10, maxD=21 at q=41), by exact SAT."""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import profile_sat as PS
from pysat.solvers import Solver

m=33; q=41; t=27
A=(1,2); mu=(2,)*10+(1,)*10
lam=[q-a for a in A]+list(mu)
print('lam sum',sum(lam),'expected Delta',2*q+t)
assert sum(lam)==2*q+t
found=[]
for rho in range(0,m-1):
    built,why=PS.build_profile_cnf(m,q,rho,lam,enforce_W_neg=False,min_D=21)
    if built is None:
        continue
    cnf,X,dom,rstar,eps=built
    t0=time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        sat=s.solve(); model=s.get_model() if sat else None
    if sat:
        lev=PS.decode_levels(model,X,dom,m)
        res=PS.raw_verify(q,t,A,mu,m,rho,lev)
        print('WITNESS rho=',rho,'D=',res['D'],'W=',res['W'],'e=',res['e'],'c=',res['c'],'ell=',res['ell'],'prim=',res['prim'])
        found.append((rho,res))
        # save first few
        if len(found)>=3: break
    else:
        print('rho',rho,'UNSAT',round(time.time()-t0,3))
print('found',len(found))
if found:
    with open(os.path.join(os.path.dirname(__file__),'..','certs','t27_worst_witness.json'),'w') as f:
        json.dump([{**dict(rho=rho),**res} for rho,res in found], f)
