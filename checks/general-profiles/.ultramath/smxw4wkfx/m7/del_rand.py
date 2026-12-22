import random
from semi import invariants, reach_below
from explore_del import rand_semi

rng=random.Random(42)
fail=0; checked=0; worst=None
for t in range(20000):
    q=rng.randint(8,14); n=rng.choice([3,3,4,4,5,5,6])
    inv=rand_semi(n,q,rng=rng)
    if not inv: continue
    P=inv['Pcap']; c=inv['c']; G=inv['G']; m=inv['m']
    if n<=2: continue
    best=None
    for i in range(1,len(P)):
        Q=P[:i]+P[i+1:]
        r=reach_below(Q,c+m+1,c)
        if r[c-1]: continue
        try: invT=invariants(Q,c)
        except Exception: continue
        if invT['Pcap']!=Q: continue
        dG=G-invT['G']
        if best is None or dG>best[0]: best=(dG,i,invT['G'])
    checked+=1
    if best is None or best[0]<0:
        fail+=1
        if worst is None or (best and best[0]<worst[0]) or best is None:
            worst=(best[0] if best else None,m,q,inv['rho'],P,G,best)
print('checked',checked,'fail',fail,'worst',worst)
