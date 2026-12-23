#!/usr/bin/env python3
"""Deterministic sample measurement of the regional-closure+reflection filter
on the 46,898 arithmetic survivors (not a full sweep)."""
import sys, os, json, random, time
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,HERE); sys.path.insert(0,REPO+'/.ultramath/smxym6ggh/m2'); sys.path.insert(0,REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr, closure_lib as cl
from pysat.solvers import Solver
cnt,hits,alive=lr.load_all()
surv=[json.loads(l) for l in open(os.path.join(os.path.dirname(HERE),'certs/arith_surv_delta43.jsonl'))]
surv_keys=sorted((r['idx'],r['rho']) for r in surv)
rnd=random.Random(20261222); sample=rnd.sample(surv_keys,120)
res=[]; nk=0; t0=time.time()
for idx,rho in sample:
    h=hits[idx]; lm=cl.hit_lm(h)
    cnf=cl.build_regional_reflect(h['m'],rho,lm,q=9)
    if cnf is None:
        st='empty'
    else:
        with Solver(name='cadical195',bootstrap_with=cnf.clauses) as s:
            sat=s.solve()
        st='sat' if sat else 'unsat'
    res.append([idx,rho,st])
    if st!='sat': nk+=1
# independent kissat404 cross-check on the first 20 unsat records
uns=[r for r in res if r[2]=='unsat']
for idx,rho,st in uns[:20]:
    h=hits[idx]; lm=cl.hit_lm(h)
    cnf=cl.build_regional_reflect(h['m'],rho,lm,q=9)
    with Solver(name='kissat404',bootstrap_with=cnf.clauses) as s:
        ok=s.solve()
    assert not ok,(idx,rho,'kissat SAT disagreement')
out=dict(Delta=43, sample_size=len(sample), seed=20261222,
         source="certs/arith_surv_delta43.jsonl",
         unsat=nk, sat=len(sample)-nk,
         kissat_crosschecked_unsat=min(20,len(uns)),
         records=res)
json.dump(out,open(os.path.join(os.path.dirname(HERE),'certs/regional_sample_delta43.json'),'w'),indent=1,sort_keys=True)
print('regional sample',len(sample),'unsat',nk,'sat',len(sample)-nk,'time',round(time.time()-t0,2))
