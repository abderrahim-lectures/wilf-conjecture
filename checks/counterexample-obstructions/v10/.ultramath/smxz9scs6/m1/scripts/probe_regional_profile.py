#!/usr/bin/env python3
import sys, os, json, time, random, itertools
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2'); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr, closure_lib as cl, pairbound as pb
import primcap_lib as pc, primcap_split_lib as ps, refl_lib as rl
from pysat.solvers import Solver
cnt,hits,alive=lr.load_all()
surv=[json.loads(l) for l in open('work/arith_surv.jsonl')]
random.seed(202); sample=random.sample(surv,60)
tb=ts=tk=0; kills={}
hcounts=[]
for r in sample:
    i,rho=r['idx'],r['rho']; h=hits[i]; lm=cl.hit_lm(h); m=h['m']
    # count arithmetic passing h
    n=pb.level_counts(h['lam'],h['alpha_q']); aq=h['alpha_q']; rem=h['n']-n[1]-1
    gc=pc.geom_caps(m,rho); gcs=ps.geom_caps_split(m,rho); n9=n[9]
    hp=0
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if ps.primcap_split_ok_for_h(n,hd,m,rho,gc,gcs,aq,rem) and rl.reflection_ok_counts(n,hd,m,rho):
            hp+=1
    hcounts.append(hp)
    t0=time.time(); cnf=cl.build_regional_reflect(m,rho,lm,q=9); tb+=time.time()-t0
    t0=time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        okc=s.solve()
    ts+=time.time()-t0
    t0=time.time()
    with Solver(name='kissat404', bootstrap_with=cnf.clauses) as s:
        okk=s.solve()
    tk+=time.time()-t0
    assert okc==okk
    kills[okc]=kills.get(okc,0)+1
print('sample60 h_pass counts:',sorted(hcounts)[:10],'... max',max(hcounts),'avg',round(sum(hcounts)/len(hcounts),1))
print('regional results sat/unsat:',kills,'build',round(tb,2),'cadical',round(ts,2),'kissat',round(tk,2))
