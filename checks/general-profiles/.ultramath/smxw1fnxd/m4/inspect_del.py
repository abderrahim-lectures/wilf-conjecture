from ns import inv_from_gens_conductor
from math import comb
def K(n,q): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
def show(gens,c,delete=None):
    S=inv_from_gens_conductor(gens,c)
    if delete is None:
        U=S
    else:
        U=inv_from_gens_conductor([x for x in gens if x!=delete],c)
    q=S["q"]; n=S["n"]; nU=U["n"]
    print("q",q,"n",n,"nU",nU,"rho",S["rho"])
    for name,I in [("S",S),("U",U)]:
        print(name,"gap",I["gap"],"D",I["D"],"J",I["J"],"Lp",I["Lp"],"K",K(I["n"],q),"K+rho-nLp+(n-1)qD-nJ",K(I["n"],q)+I["rho"]-I["n"]*I["Lp"]+(I["n"]-1)*q*I["D"]-I["n"]*I["J"])
    print("diff gap",S["gap"]-U["gap"])
    print("dK",K(n,q)-K(nU,q),"dLp term", -n*S["Lp"]+nU*U["Lp"],"dE",(n-1)*q*S["D"]-n*S["J"]-((nU-1)*q*U["D"]-nU*U["J"]))
    print("D_S-D_U",S["D"]-U["D"],"J_S-J_U",S["J"]-U["J"])
    print("beta S T",S["T"],"p",S["p"]); print("beta U T",U["T"],"p",U["p"])

show([4677,5681,5682,5737,5747],52794,5681)
print('--- shifted q7 n3 del')
show([43, 44, 43+7, 43+49], 270, 44)
print('--- example q5 fail <4,7>')
show([4,7],28,7)  # c? S=<4,7>: c? max ap? compute c maybe 18? use c from inv
