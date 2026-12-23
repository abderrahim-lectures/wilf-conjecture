#!/usr/bin/env python3
import sys, os, time, itertools, random
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2'); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr
import pairbound as pb, regionbound as rb, primcap_lib as pc, refl_lib as rl, closure_lib as cl
cnt,hits,alive=lr.load_all()
ncache={}
def get_n(i):
    if i not in ncache:
        h=hits[i]; ncache[i]=pb.level_counts(h['lam'],h['alpha_q'])
    return ncache[i]
gccache={}
def get_gc(m,rho):
    if (m,rho) not in gccache: gccache[(m,rho)]=pc.geom_caps(m,rho)
    return gccache[(m,rho)]
def prim_kill(i,rho):
    h=hits[i]; m=h['m']; aq=h['alpha_q']; n=get_n(i)
    rem=h['n']-n[1]-1
    caps=rb.region_caps_split(m,rho); gc=get_gc(m,rho); n9=n[9]
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if not rb.allocation_ok(n,hd,caps,n9): continue
        if pc.primcap_ok_for_h(n,hd,m,rho,gc,aq,rem): return False
    return True
random.seed(1357)
sample=random.sample(alive,120)
t0=time.time()
tab={}
for idx,(i,rho) in enumerate(sample):
    pk=prim_kill(i,rho)
    h=hits[i]; m=h['m']
    cnf=cl.build_regional_reflect(m,rho,cl.hit_lm(h),q=9)
    rk = True if cnf is None else (not cl.solve_cnf(cnf))
    tab[(pk,rk)]=tab.get((pk,rk),0)+1
print('120 sample crosstab (prim_kill, regional_kill):',tab,'time',round(time.time()-t0,2))
