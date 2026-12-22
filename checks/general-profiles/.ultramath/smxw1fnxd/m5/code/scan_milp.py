import sys, time
from code.milp_q7 import build_milp
from code.multiset_bound2 import breakpoints
from fractions import Fraction
q=7
bps=breakpoints(q)
def comps(total, parts, prefix=[]):
    if parts==1:
        yield prefix+[total]; return
    for v in range(0,total+1):
        yield from comps(total-v,parts-1,prefix+[v])
nmax=int(sys.argv[1]) if len(sys.argv)>1 else 4
neg=[]; cnt=0; t0=time.time()
for n in range(2,nmax+1):
    for comp in comps(n,q-1):
        if comp[0]<1: continue
        p=[0]+comp+[0]
        worst=None
        for lam,mu in zip(bps,bps[1:]):
            val,info=build_milp(q,p,lam,mu,use_C=True)
            if val is None: continue
            cnt+=1
            if worst is None or val<worst[0]: worst=(val,lam,mu)
        if worst and worst[0] < -1e-6:
            neg.append((worst[0],n,tuple(comp),str(worst[1]),str(worst[2])))
            print("NEG",neg[-1], flush=True)
        print(f"done n={n} comp={comp} worst={None if worst is None else round(worst[0],3)} elapsed={time.time()-t0:.1f}", flush=True)
print("TOTAL",cnt,"neg",len(neg))
for x in neg: print(x)
