from ns import inv_from_gens_conductor
from math import comb
def K(n,q): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
cases=[([5,8],28,8),([4,9],24,9),([5,9],32,9),([3,10],18,10),([3,11],20,11)]
for gens,c,b in cases:
    S=inv_from_gens_conductor(gens,c)
    if S["q"] not in (6,7): print("skip",gens,c,S["q"]); continue
    U=inv_from_gens_conductor([x for x in gens if x!=b],c)
    print("gens",gens,"c",c,"q",S["q"],"rho",S["rho"],"n",S["n"],"p",S["p"],"gap",S["gap"],"strong",S["strong_gap"])
    print("  U n",U["n"],"p",U["p"],"gap",U["gap"],"diff",S["gap"]-U["gap"])
    print("  S D,J,Lp",S["D"],S["J"],S["Lp"],"U D,J,Lp",U["D"],U["J"],U["Lp"],"dK",K(S["n"],S["q"])-K(U["n"],S["q"]))
    print("  beta S",[(r,[S["beta"][j][r] for j in range(1,S["q"]+1)]) for r in range(2,S["q"]+1) if S["T"][r]])
    print("  beta U",[(r,[U["beta"][j][r] for j in range(1,U["q"]+1)]) for r in range(2,U["q"]+1) if U["T"][r]])
