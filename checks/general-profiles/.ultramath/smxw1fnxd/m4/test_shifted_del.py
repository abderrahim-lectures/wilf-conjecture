from ns import inv_from_gens_conductor
for q in range(4,13):
    for n in range(2,7):
        if n==2: B=[0]
        else: B=[0]+[q**i for i in range(n-2)]
        D=max(B)
        K=min((q-2)*D, D+1)+1  # > max
        # ensure K > (q-2)D and > D+1
        K=max((q-2)*D, D+1)+1
        m=(q-1)*(K+D)+1
        rho=m-2*K
        if not (0<=rho<m): continue
        c=(q-1)*m+2*K
        a=m+K
        A=[a+b for b in B]
        gens=[m]+A
        S=inv_from_gens_conductor(gens,c)
        # check concentrated
        conc = all(x==0 for x in S["p"][2:q])
        line=f"q={q} n={n} m={m} c={c} qS={S['q']} nS={S['n']} rho={S['rho']} gap={S['gap']} strong={S['strong_gap']} conc={conc}"
        # test deletion of each non-m primitive below c
        if S["q"]==q and S["n"]==n:
            P=[x for x in S["P"] if x<c and x!=m]
            diffs=[]
            for x in P[:3]:
                U=inv_from_gens_conductor([y for y in gens if y!=x],c)
                if U["q"]==q:
                    diffs.append((x, S["gap"]-U["gap"]))
            line+=f" deltas={diffs}"
        print(line)
