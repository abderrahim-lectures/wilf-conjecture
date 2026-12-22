#!/usr/bin/env python3
"""Construct actual numerical semigroups attaining D=2m/3-1 (m=33) in sparse
layers t=28 and t=29 (sharpness of the uniform order-3 cycle bound)."""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import profile_sat as PS
from pysat.solvers import Solver
m=33; q=41
out=[]
for t, rests in [(28, [(2,)*11+(1,)*9, (2,)*10+(1,)*11]), (29, [(2,)*11+(1,)*10, (2,)*10+(1,)*12])]:
    found=None
    for mu in rests:
        A=(1,2); lam=[q-a for a in A]+list(mu)
        assert sum(lam)==2*q+t, (t,sum(lam),2*q+t)
        for rho in range(0,m-1):
            built,why=PS.build_profile_cnf(m,q,rho,lam,enforce_W_neg=False,min_D=21)
            if built is None: continue
            cnf,X,dom,rstar,eps=built
            with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
                sat=s.solve(); model=s.get_model() if sat else None
            if sat:
                lev=PS.decode_levels(model,X,dom,m)
                res=PS.raw_verify(q,t,A,mu,m,rho,lev)
                print(f"t={t} mu={mu} rho={rho} D={res['D']} W={res['W']} e={res['e']} c={res['c']} ell={res['ell']}")
                found=dict(t=t,A=list(A),mu=list(mu),rho=rho,**res)
                break
        if found: break
    if found: out.append(found)
with open(os.path.join(os.path.dirname(__file__),'..','certs','t2829_sharp_witness.json'),'w') as f:
    json.dump(out,f)
print('saved',len(out))
