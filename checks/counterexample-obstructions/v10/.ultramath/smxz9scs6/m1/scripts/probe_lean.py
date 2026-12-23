#!/usr/bin/env python3
import sys, os, json, time, random
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2'); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr, closure_lib as cl, closure_fast as cf
cnt,hits,alive=lr.load_all()
surv=[json.loads(l) for l in open('work/arith_surv.jsonl')]
random.seed(202); sample=random.sample(surv,60)
tbuild=tsolve=0; kb=0; mism=0; sat=0
for idx,r in enumerate(sample):
    i,rho=r['idx'],r['rho']; h=hits[i]; lm=cl.hit_lm(h)
    t0=time.time(); cnfl=cf.build_regional_reflect_lean(h['m'],rho,lm,q=9)
    if cnfl is None: ok=False
    else:
        tbuild+=time.time()-t0
        t0=time.time(); ok=cf.solve_lean(cnfl); tsolve+=time.time()-t0
    kb+=1 if not ok else 0
    sat+=1 if ok else 0
    if idx<10:
        cnf0=cl.build_regional_reflect(h['m'],rho,lm,q=9)
        ok0=cl.solve_cnf(cnf0) if cnf0 is not None else False
        if ok0!=ok:
            mism+=1; print('MISMATCH',r,ok,ok0)
print('sample60 lean build',round(tbuild,2),'solve',round(tsolve,2),'unsat',kb,'sat',sat,'mism',mism)
