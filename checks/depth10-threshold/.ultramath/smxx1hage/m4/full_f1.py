from math import comb
from itertools import product

def feasible_lambda_parts(q, m, parts, rho):
    # deficits d_1..d_{m-1}, multiset of positive = parts, d_{r*}=0, exact Kunz
    # brute force for tiny cases; here specialized check via DP for F1
    pass

def check_F1(q):
    m=20
    # multiset small: 3^3,2^5,1^5,0^5 over 18 residues !=10
    # pairs a, a+10 for a=1..9
    target=(5,5,3) # counts of 0,1,2? let's use dict counts
    mult={0:5,1:5,2:5,3:3}
    sols=[]
    for rho in range(0,m-1): # rho<=m-2
        rstar=m-1-rho
        if rstar==10:
            continue # d_10=q-2>0
        # delta function
        def delta(r): return 1 if r>rstar else 0
        d10=q-2
        # DP over pairs collect count vectors (c0,c1,c2,c3) and example assignment
        # state: tuple counts (n0,n1,n2,n3) -> one assignment dict
        states={(0,0,0,0): {}}
        for a in range(1,10):
            new={}
            for (u,v) in product(range(4), repeat=2):
                # constraints v-u in [L_a,U_a]
                # from pair (10,a): c=(10+a)%20 = a+10 (since a<=9)
                # g_a = -2 - delta(a+10)+delta(10)+delta(a)
                ga = -2 - delta(a+10)+delta(10)+delta(a)
                # reverse pair (10,a+10): c=a, eps=1
                # g_{a+10} = -3 - delta(a)+delta(10)+delta(a+10)
                gb = -3 - delta(a)+delta(10)+delta(a+10)
                # v >= u + ga ; u >= v + gb  -> v-u >= ga and v-u <= -gb
                if v-u < ga or v-u > -gb:
                    continue
                # forced d_rstar=0
                if a==rstar and u!=0: continue
                if a+10==rstar and v!=0: continue
                add=[0,0,0,0]
                add[u]+=1; add[v]+=1
                for state,assign in states.items():
                    ns=tuple(state[i]+add[i] for i in range(4))
                    if any(ns[i]>mult[i] for i in range(4)): continue
                    if ns not in new:
                        na=dict(assign); na[a]=u; na[a+10]=v; new[ns]=na
            states=new
        full=tuple(mult[i] for i in range(4))
        if full in states:
            sols.append((rho,states[full]))
    return sols

def check_F2(q):
    m=21
    # largest q-2 self pair forces 2i=0 mod21 impossible
    return []

if __name__=='__main__':
    for q in [26,27,30]:
        sols=check_F1(q)
        print('q',q,'F1 sols',len(sols))
        for rho,a in sols[:5]:
            print(' rho',rho, sorted(a.items()))
    print('F2 sols', len(check_F2(26)))
