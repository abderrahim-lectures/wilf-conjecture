#!/usr/bin/env python3
import sys, os, time, itertools, random
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2'); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr
import pairbound as pb, regionbound as rb, primcap_lib as pc, primcap_split_lib as ps, refl_lib as rl, closure_lib as cl
cnt,hits,alive=lr.load_all()
ncache={}
def get_n(i):
    if i not in ncache:
        h=hits[i]; ncache[i]=pb.level_counts(h['lam'],h['alpha_q'])
    return ncache[i]
def prim_test(i,rho):
    h=hits[i]; m=h['m']; aq=h['alpha_q']; n=get_n(i)
    rem=h['n']-n[1]-1; n9=n[9]
    gc=pc.geom_caps(m,rho); gcs=ps.geom_caps_split(m,rho)
    comb=ref=False
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if ps.primcap_split_ok_for_h(n,hd,m,rho,gc,gcs,aq,rem):
            comb=True
            if rl.reflection_ok_counts(n,hd,m,rho): ref=True; break
    return not comb, not ref
random.seed(2468)
sample=random.sample(alive,150)
t0=time.time(); stats={}
for i,rho in sample:
    pk,pr=prim_test(i,rho)
    h=hits[i]; cnf=cl.build_regional_reflect(h['m'],rho,cl.hit_lm(h),q=9)
    rk=True if cnf is None else (not cl.solve_cnf(cnf))
    stats[(pk,pr,rk)]=stats.get((pk,pr,rk),0)+1
print('150 stats (comb_kill, comb+refl_kill, regional_reflect_kill):',stats,'time',round(time.time()-t0,2))
# compute unions
k_comb=sum(v for (a,b,c),v in stats.items() if a)
k_combR=sum(v for (a,b,c),v in stats.items() if b)
k_reg=sum(v for (a,b,c),v in stats.items() if c)
k_union=sum(v for (a,b,c),v in stats.items() if b or c)
print('kills comb',k_comb,'combR',k_combR,'reg',k_reg,'union',k_union,'of 150')
