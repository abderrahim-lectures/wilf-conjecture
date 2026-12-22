#!/usr/bin/env python3
"""Construct actual q=9, p_q=1, Delta=41 numerical semigroups via global SAT
and record exact invariants from raw Apery verification."""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import global_sat as G
from pysat.solvers import Solver
pairs=[(34,0),(34,1),(34,2),(34,3),(34,4),(34,5),(35,0),(35,2),(36,0)]
out=[]
for m,rho in pairs:
    built=G.build_global_cnf(m,rho,Delta=41,pq=1,max_e=None)
    cnf,X,dom,rstar,eps,Z=built
    t0=time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        sat=s.solve(); model=s.get_model() if sat else None
    if not sat:
        print('m',m,'rho',rho,'UNSAT(any)',time.time()-t0); continue
    lev=G.decode_levels(model,X,dom,m)
    res=G.raw_verify(m,rho,lev)
    print(f"m={m} rho={rho} e={res['e']} D={res['D']} W={res['W']} pq={res['pq']} c={res['c']} ell={res['ell']} t={time.time()-t0:.2f}s")
    out.append({**dict(m=m,rho=rho),**{k:res[k] for k in ('e','D','W','pq','c','ell','g','Delta')},'lev':res['lev'],'prim':res['prim']})
with open(os.path.join(os.path.dirname(__file__),'..','certs','q9_delta41_examples.json'),'w') as f:
    json.dump(out,f)
print('saved',len(out))
