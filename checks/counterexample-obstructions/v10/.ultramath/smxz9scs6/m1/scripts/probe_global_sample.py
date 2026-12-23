#!/usr/bin/env python3
import sys, os, time, random, pickle
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE)
sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr
import closure_lib as cl
cnt,hits,alive=lr.load_all()
byhit=Counter(i for i,r in alive)
alive_hits=sorted(byhit)
random.seed(1)
sample=random.sample(alive_hits,200)
t0=time.time(); ums=0; sats=0; empt=0; kills=0
for i in sample:
    h=hits[i]; lm=cl.hit_lm(h)
    cnf=cl.build_global(h['m'],lm,q=9)
    if cnf is None:
        empt+=1; ums+=1
    else:
        ok=cl.solve_cnf(cnf)
        if ok: sats+=1
        else: ums+=1
    if cnf is None or not ok: kills+=byhit[i]
print('sample hits',len(sample),'UNSAT/empty',ums,'SAT',sats,'calls killed sample',kills,'total sample calls',sum(byhit[i] for i in sample),'time',round(time.time()-t0,2))
