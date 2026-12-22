import random, math, sys
from functools import reduce
from ns import inv_from_generators, inv_from_gens_conductor
qtargets=set(int(x) for x in sys.argv[1].split(','))
random.seed(5)
stats={}; bad=[]
for it in range(3000):
    m=random.randint(8,30)
    ngen=random.randint(1,min(5,m-1))
    gens={m}
    while len(gens)<ngen+1: gens.add(m+random.randint(1,3*m))
    if reduce(math.gcd,gens)!=1: gens.add(m+1)
    gens=sorted(gens)
    try: inv=inv_from_generators(gens)
    except AssertionError: continue
    q=inv["q"]
    if q not in qtargets: continue
    P=inv["P"]; c=inv["c"]; rho=inv["rho"]
    lev=lambda x:(x+rho)//m
    bylev={}
    for x in P:
        if x<c and x!=m: bylev.setdefault(lev(x),[]).append(x)
    for j,Q in bylev.items():
        U=inv_from_gens_conductor([x for x in P if x not in Q],c)
        diff=inv["gap"]-U["gap"]
        key=(q,j); st=stats.setdefault(key,[0,10**9,-10**9]); st[0]+=1; st[1]=min(st[1],diff); st[2]=max(st[2],diff)
        if diff<0 and len(bad)<15: bad.append((gens,q,j,diff,inv["gap"],U["gap"],inv["p"]))
    # all non-m
    Qall=[x for x in P if x<c and x!=m]
    if Qall:
        U=inv_from_gens_conductor([x for x in P if x not in Qall],c)
        diff=inv["gap"]-U["gap"]
        key=(q,'all'); st=stats.setdefault(key,[0,10**9,-10**9]); st[0]+=1; st[1]=min(st[1],diff); st[2]=max(st[2],diff)
        if diff<0 and len(bad)<15: bad.append((gens,q,'all',diff,inv["gap"],U["gap"],inv["p"]))
for k in sorted(stats,key=str): print(k,stats[k])
print("bad",len(bad))
for b in bad: print(b)
