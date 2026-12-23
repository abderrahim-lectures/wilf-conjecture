#!/usr/bin/env python3
import sys, os, json, time, random
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2'); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr, closure_lib as cl, closure_fast as cf
cnt,hits,alive=lr.load_all()
surv=[json.loads(l) for l in open('work/arith_surv.jsonl')]
random.seed(202); sample=random.sample(surv,60)
# compute full statuses first
full=[]
for r in sample:
    i,rho=r['idx'],r['rho']; h=hits[i]; lm=cl.hit_lm(h)
    c=cf.build_regional_reflect_lean(h['m'],rho,lm,q=9)
    full.append(c is not None and cf.solve_lean(c))
unsat_idx=[k for k,ok in enumerate(full) if not ok]
print('unsat full',len(unsat_idx),'of',len(sample))
subsets=[
 ('no_refl',None,False),
 ('refl_only_nocl',set(),True),
 ('LL_all',{'LL0','LL1'},False),
 ('LH',{'LH'},False),
 ('HH_all',{'HH1','HH0'},False),
 ('HH1',{'HH1'},False),
 ('LL0',{'LL0'},False),
 ('LL1',{'LL1'},False),
 ('LL0_LL1_HH',{'LL0','LL1','HH1','HH0'},False),
 ('no_HH1',{'LL0','LL1','LH','HH0'},False),
 ('no_LL0',{'LL1','LH','HH1','HH0'},False),
]
for name,kinds,refl in subsets:
    t0=time.time(); killed=0; ksat=0
    for k in unsat_idx:
        r=sample[k]; i,rho=r['idx'],r['rho']; h=hits[i]; lm=cl.hit_lm(h)
        c=cf.build_regional_reflect_lean(h['m'],rho,lm,q=9,reflection=refl,kinds=kinds)
        ok=(c is not None and cf.solve_lean(c))
        if not ok: killed+=1
        else: ksat+=1
    print(name,'kills of 13 full-unsat:',killed,'sat',ksat,'time',round(time.time()-t0,2))
