#!/usr/bin/env python3
import sys, os, time, itertools, random
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
import load_residual as lr
import pairbound as pb, regionbound as rb
import primcap_lib as pc, refl_lib as rl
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
    hh=h; lm_counts=[0]*10
    for u in range(1,10): lm_counts[u]=n[u]
    rem=h['n'] - n[1] - 1
    caps=rb.region_caps_split(m,rho); gc=get_gc(m,rho)
    n9=n[9]
    a_all=0; a_prim=0; a_refl=0; a_combo=0
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if not rb.allocation_ok(n,hd,caps,n9): continue
        a_all+=1
        if pc.primcap_ok_for_h(n,hd,m,rho,gc,aq,rem):
            a_prim+=1
            ro=rl.reflection_ok_counts(n,hd,m,rho)
            if ro:
                a_refl+=1; break
    return a_all,a_prim,a_refl

random.seed(4242)
sample=random.sample(alive,500)
t0=time.time(); stat=[0,0,0]
for i,rho in sample:
    a,b,c=call_test(i,rho); stat[0]+=1; stat[1]+= (b==0); stat[2]+=(c==0)
print('sample',len(sample),'A-combo kills',stat[1],'A+primcap kills',stat[1], 'A+primcap+refl kills',stat[2],'time',round(time.time()-t0,2))
