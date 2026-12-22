import random
from semi import invariants, reach_below

def rand_semi(n,q_target,m=None,rng=random):
    if m is None: m=rng.randint(n+1,80)
    # choose n-1 generators in (m, q*m)
    gens=[m]
    maxg=(q_target+1)*m
    for _ in range(n-1):
        gens.append(rng.randint(m+1,maxg))
    gens=sorted(set(gens))
    if len(gens)<n: return None
    # choose c around q_target*m - rho, rho in [0,m-1], with c-1 not reachable and > max gens
    rho=rng.randrange(m)
    c=q_target*m-rho
    if c<=max(gens): return None
    # check c-1 not in generated semigroup
    lim=c+m+1
    r=reach_below(gens,lim,c)
    if c-1 not in range(lim) or r[c-1]: return None
    # check minimal gens exactly gens (primitive in S)
    try:
        inv=invariants(gens,c)
    except Exception: return None
    if inv['Pcap']!=gens: return None
    return inv

rng=random.Random(1)
best={}
for t in range(2000):
    q=rng.randint(8,14)
    n=rng.choice([3,3,3,4,4,5])
    inv=rand_semi(n,q,rng=rng)
    if not inv: continue
    G=inv['G']; key=(q,n)
    if key not in best or G<best[key][0]: best[key]=(G,inv)
for k in sorted(best): print(k, best[k][0], best[k][1]['m'],best[k][1]['rho'],best[k][1]['Pcap'], best[k][1]['alpha'])
