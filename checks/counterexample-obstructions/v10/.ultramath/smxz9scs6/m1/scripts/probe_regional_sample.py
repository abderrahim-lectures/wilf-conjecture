#!/usr/bin/env python3
import sys, os, time, random
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE)
sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr
import closure_lib as cl
cnt,hits,alive=lr.load_all()
random.seed(777)
sample=random.sample(alive,100)
t0=time.time(); kill=0; sat=0; emp=0; times=[]
for i,rho in sample:
    h=hits[i]; lm=cl.hit_lm(h); m=h['m']
    t1=time.time()
    cnf=cl.build_regional_reflect(m,rho,lm,q=9)
    if cnf is None:
        emp+=1; kill+=1
    else:
        ok=cl.solve_cnf(cnf)
        if ok: sat+=1
        else: kill+=1
    times.append(time.time()-t1)
print('sample',len(sample),'killed',kill,'(empty',emp,') sat',sat,'time',round(time.time()-t0,2),'mean',round(sum(times)/len(times),3),'max',round(max(times),3))
