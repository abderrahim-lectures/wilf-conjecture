import random, math
from functools import reduce
from ns import inv_from_generators
random.seed(21)
mins={}; ex=[]
for it in range(2500):
    m=random.randint(5,30)
    ngen=random.randint(1,min(6,m-1))
    gens={m}
    while len(gens)<ngen+1: gens.add(m+random.randint(1,3*m))
    if reduce(math.gcd,gens)!=1: gens.add(m+1)
    gens=sorted(gens)
    try: inv=inv_from_generators(gens)
    except AssertionError: continue
    q=inv["q"]
    if q not in (5,6,7,8): continue
    key=(q, inv["p"][1]==1)
    st=mins.setdefault(key,[0,10**9]);
    if inv["strong_gap"]<st[1]:
        st[1]=inv["strong_gap"]; st[0]=it
    if inv["strong_gap"]<0 and len(ex)<30:
        ex.append((q,inv["p"][1],inv["strong_gap"],inv["gap"],inv["rho"],gens,inv["c"],inv["n"]))
for k in sorted(mins,key=str): print(k,mins[k])
print("neg examples",len(ex))
for e in ex[:20]: print(e)
