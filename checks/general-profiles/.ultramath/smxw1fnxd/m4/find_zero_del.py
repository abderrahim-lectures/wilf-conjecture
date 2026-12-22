import random, math
from functools import reduce
from ns import inv_from_generators, inv_from_gens_conductor
from math import comb
def K(n,q): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
random.seed(11)
found={}
for it in range(30000):
    m=random.randint(8,40)
    ngen=random.randint(1,min(6,m-1))
    gens={m}
    while len(gens)<ngen+1: gens.add(m+random.randint(1,4*m))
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
        if len(Q)!=1: continue
        b=next(iter(Q))
        U=inv_from_gens_conductor([x for x in P if x!=b],c)
        diff=inv["gap"]-U["gap"]
        if diff==0:
            key=(q,j)
            if key not in found:
                found[key]=(gens,b,inv,U)
                print("FOUND q,j",key,"gens",gens,"del",b,"m",m,"c",c,"rho",rho,"n",inv["n"],"p",inv["p"],"gap",inv["gap"],"D",inv["D"],"J",inv["J"],"U p",U["p"],"U D,J",U["D"],U["J"],"dK",K(inv["n"],q)-K(U["n"],q), flush=True)
    if len(found)>=8: break
