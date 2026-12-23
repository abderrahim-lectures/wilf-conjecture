#!/usr/bin/env python3
import sys, os, time, itertools, random
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE)
sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
import load_residual as lr
import pairbound as pb, regionbound as rb
import refl_lib as rl

cnt,hits,alive=lr.load_all()
# build n for hits lazily cache
ncache={}
def get_n(i):
    if i not in ncache:
        h=hits[i]
        n=pb.level_counts(h['lam'],h['alpha_q'])
        ncache[i]=n
    return ncache[i]

def call_test(i,rho, mode='AKR'):
    h=hits[i]; m=h['m']; aq=h['alpha_q']; n=get_n(i)
    caps=rb.region_caps_split(m,rho)
    n9=n[9]
    A_lo,A_hi,B_lo,B_hi=pb.region_caps(m-1-rho,rho)
    nal=0; nokA=0; nboth=0
    # enumerate h2..h8; h1=0; h9=rho-sum
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if not rb.allocation_ok(n,hd,caps,n9): continue
        l,LL8,LL9,LH9,HH9,HH10=rb.raw_components(n,hd)
        Pcaps=min(LL8,A_hi)+min(LL9,A_lo)+LH9+min(HH9,B_hi)+min(HH10,B_lo)
        if Pcaps<aq: continue
        nokA+=1
        if rl.reflection_ok_counts(n,hd,m,rho):
            nboth+=1; break
    return nokA,nboth

random.seed(12345)
sample=random.sample(alive,300)
t0=time.time(); kill=0; tot=0
for i,rho in sample:
    a,b=call_test(i,rho); tot+=1
    if b==0: kill+=1
print('sample',tot,'killed by refl after A',kill,'time',round(time.time()-t0,2),'s')
