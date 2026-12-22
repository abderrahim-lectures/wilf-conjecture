import random, math, sys
from functools import reduce
from ns import apery_from_generators
from fast_search_w0 import fast_w0
random.seed(9)
qtargets={6,7}
best={}; ex={}; cnt={}
for it in range(40000):
    m=random.randint(8,100)
    a=random.randint(1,5*m); b=random.randint(a+1,6*m)
    gens=sorted({m,m+a,m+b})
    if reduce(math.gcd,gens)!=1: continue
    w=apery_from_generators(gens)
    q,rho,n,W0,c,P,nL,dq=fast_w0(w)
    if q not in qtargets: continue
    cnt[q]=cnt.get(q,0)+1
    if q not in best or W0<best[q]:
        best[q]=W0; ex[q]=(gens,m,c,rho,n,nL,dq); print("new best",q,W0,ex[q],flush=True)
print("counts",cnt,"best",best)
