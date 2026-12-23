#!/usr/bin/env python3
import sys, os, time, itertools, random
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
import load_residual as lr
import pairbound as pb, regionbound as rb, primcap_lib as pc, refl_lib as rl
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
def call_test(i,rho):
    h=hits[i]; m=h['m']; aq=h['alpha_q']; n=get_n(i)
    rem=h['n']-n[1]-1; n9=n[9]
    gc=get_gc(m,rho); caps=rb.region_caps_split(m,rho)
    ok_no=ok_A=ok_AR=0
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if pc.primcap_ok_for_h(n,hd,m,rho,gc,aq,rem):
            ok_no+=1
            if rb.allocation_ok(n,hd,caps,n9):
                ok_A+=1
                if rl.reflection_ok_counts(n,hd,m,rho):
                    ok_AR+=1
    return ok_no,ok_A,ok_AR
random.seed(4242)
sample=random.sample(alive,500)
t0=time.time(); kc=[0,0,0]
for i,rho in sample:
    a,b,c=call_test(i,rho); kc[0]+=(a==0); kc[1]+=(b==0); kc[2]+=(c==0)
print('sample',len(sample),'no-A prim kills',kc[0],'A+prim kills',kc[1],'A+prim+refl kills',kc[2],'time',round(time.time()-t0,2))
