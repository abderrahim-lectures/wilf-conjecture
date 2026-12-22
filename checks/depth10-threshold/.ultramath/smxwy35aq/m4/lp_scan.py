from typewindow import *
from explore_task4 import profiles, Lp_fun, Bfun, Rfun, band_integral
import time, json

for q in [10,11,12]:
    for n in [3,4]:
        t0=time.time()
        best=None;bp=None; vals={}
        for p in profiles(n,q):
            v,m=cellfree_value(p,q)
            Lp=Lp_fun(p)
            vals[p]=(v,Lp)
            if p[0]<n:
                if best is None or v<best:
                    best=v;bp=p
        # also concentrated
        vc=vals[(n,)+(0,)*(q-2)][0]
        print(f"q={q} n={n} min nonconc cellfree={best} at {bp}; concentrated cellfree={vc}; time {time.time()-t0:.1f}s",flush=True)
