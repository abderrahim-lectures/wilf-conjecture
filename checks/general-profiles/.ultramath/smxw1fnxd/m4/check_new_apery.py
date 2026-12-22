import random, math
from functools import reduce
from ns import inv_from_generators, invariants_from_apery, closure_generators_with_conductor
random.seed(3)
cnt_new=0; cnt_del=0; ex=[]
for it in range(8000):
    m=random.randint(3,35)
    ngen=random.randint(1,min(5,m-1))
    gens={m}
    while len(gens)<ngen+1: gens.add(m+random.randint(1,3*m))
    if reduce(math.gcd,gens)!=1: gens.add(m+1)
    gens=sorted(gens)
    try: inv=inv_from_generators(gens)
    except AssertionError: continue
    q=inv["q"]
    if q not in (6,7): continue
    P=inv["P"]; c=inv["c"]; rho=inv["rho"]
    lev=lambda x:(x+rho)//m
    for j in range(1,q):
        Q={x for x in P if x<c and x!=m and lev(x)==j}
        if not Q: continue
        keep=[x for x in P if x not in Q]
        wU=closure_generators_with_conductor(keep,c)
        invU=invariants_from_apery(wU)
        ApS=set(inv["w"]); ApU=set(wU)
        new=ApU-ApS
        if new:
            cnt_new+=1
            if len(ex)<5: ex.append((gens,c,j,inv["gap"],invU["gap"],sorted(new)[:10],inv["p"],invU["p"]))
        cnt_del+=1
        if cnt_del>=3000: break
    if cnt_del>=3000: break
print("deletions",cnt_del,"with new apery elements",cnt_new)
for e in ex: print(e)
