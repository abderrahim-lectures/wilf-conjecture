from ns import inv_from_gens_conductor
gens=[4677,5681,5682,5737,5747]; c=52794
S=inv_from_gens_conductor(gens,c)
print("S", S["q"],S["rho"],S["n"],S["gap"],S["strong_gap"],S["p"])
for q in gens[1:]:
    U=inv_from_gens_conductor([x for x in gens if x!=q],c)
    print("del",q,"-> n",U["n"],"gap",U["gap"],"diff",S["gap"]-U["gap"],"strong",U["strong_gap"])
# delete all 4 non-m
U=inv_from_gens_conductor([4677],c)
print("del all ->", U["q"],U["rho"],U["n"],U["gap"])
