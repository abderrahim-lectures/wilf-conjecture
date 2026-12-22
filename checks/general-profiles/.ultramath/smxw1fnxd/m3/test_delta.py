import random
from explore import analyze_c, delta_components
from sample_q7 import random_semigroup_q
rng=random.Random(42)
mins={}
bad=0; cnt=0
for it in range(20000):
    r=random_semigroup_q(70,7,rng)
    if r is None: continue
    cnt+=1
    K,S,rho,nLp=delta_components(r)
    Delta=K+S
    margin=Delta-nLp
    if margin<0:
        bad+=1
        if bad<20:
            print('NEG Delta-nLp',margin,'Delta',Delta,'nLp',nLp,'rho',rho,'prof',r['pvec'],'b',r['b'][2:8],'m,c',r['m'],r['c'])
    key=(r['n'], tuple(r['pvec'][:6]))
    if key not in mins or margin<mins[key][0]:
        mins[key]=(margin,Delta,rho,nLp,r['m'],r['c'],r['b'][2:8])
print('cnt',cnt,'bad',bad)
print('min margins by n:')
from collections import defaultdict
byn=defaultdict(list)
for (n,prof),v in mins.items(): byn[n].append((v[0],prof,v))
for n in sorted(byn)[:15]:
    arr=sorted(byn[n])[:5]
    print('n=',n,'count',len(byn[n]))
    for x in arr: print('  ',x[0],'prof',x[1],'Delta,rho,nLp,m,c,b',x[2][1:])
