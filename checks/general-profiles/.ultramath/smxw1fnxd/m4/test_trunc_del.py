from ns import inv_from_gens_conductor
gens=[4677,5681,5682,5737,5747]
for c in [52794,48117,43440,38763,34086,29409,24732,20055,15378,10701,6024]:
    S=inv_from_gens_conductor(gens,c)
    if S["q"]>=4:
        deltas=[]
        for x in gens[1:]:
            U=inv_from_gens_conductor([y for y in gens if y!=x],c)
            if U["q"]==S["q"]:
                deltas.append(S["gap"]-U["gap"])
        print("c",c,"q",S["q"],"rho",S["rho"],"n",S["n"],"gap",S["gap"],"strong",S["strong_gap"],"deltas",deltas)
