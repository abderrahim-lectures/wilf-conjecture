import random, math
from functools import reduce
from ns import inv_from_generators
random.seed(5)
mins={}; ex=[]
for it in range(6000):
    m=random.randint(10,150)
    a=random.randint(1,m-2); b=random.randint(a+1,m-1)
    gens=sorted({m,m+a,m+b})
    if reduce(math.gcd,gens)!=1: continue
    try: inv=inv_from_generators(gens)
    except AssertionError: continue
    q=inv["q"]
    if q not in (6,7): continue
    key=(q,inv["p"][1]==1)
    st=mins.setdefault(key,[0,10**9]);
    if inv["strong_gap"]<st[1]: st[1]=inv["strong_gap"]; st[0]=it
    if inv["strong_gap"]<0 and len(ex)<20:
        ex.append((q,inv["p"],inv["strong_gap"],inv["gap"],inv["rho"],gens,inv["c"],inv["n"]))
for k in sorted(mins,key=str): print(k,mins[k])
print("neg",len(ex))
for e in ex[:20]: print(e)
