#!/usr/bin/env python3
"""From-definitions verification of the exact-minimum witnesses at
q=5,n=3 and q=7,n=3 using exact Dijkstra/Apery and min-plus mu."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from witness_eval import eval_semigroup_gens

CASES = [
    # name, m, q, rho, generators > m, expected n, expected profile levels 1..q-1, expected W0
    ("q4_prof0_min", 14, 4, 0, [22, 23], 3, [3,0,0], -1),
    ("q4_prof1_min", 13, 4, 0, [21, 32], 3, [2,1,0], 2),
    ("q4_prof2_min", 7, 4, 0, [15, 17], 3, [1,2,0], 0),
    ("q5_prof0_min", 19, 5, 5, [26, 27], 3, [3,0,0,0], -1),
    ("q5_prof1_min", 13, 5, 2, [22, 25], 3, [2,1,0,0], 3),
    ("q5_prof2_min", 13, 5, 8, [22, 23], 3, [1,2,0,0], 0),
    ("q6_prof0_min", 23, 6, 0, [39, 40], 3, [3,0,0,0,0], -3),
    ("q6_prof0_min_alt", 26, 6, 0, [44, 45], 3, [3,0,0,0,0], -3),
    ("q6_prof1_min", 23, 6, 8, [36, 38], 3, [2,1,0,0,0], 2),
    ("q6_prof2_min", 19, 6, 8, [30, 31], 3, [1,2,0,0,0], -1),
    ("q4_n2_prof0_min", 5, 4, 0, [6], 2, [2,0,0], 0),
    ("q4_n2_prof1_min", 3, 4, 0, [7], 2, [1,1,0], 0),
    ("q5_n2_prof0_min", 5, 5, 1, [7], 2, [2,0,0,0], 0),
    ("q5_n2_prof1_min", 4, 5, 2, [7], 2, [1,1,0,0], 0),
    ("q6_n2_prof0_min", 7, 6, 0, [8], 2, [2,0,0,0,0], 0),
    ("q6_n2_prof1_min", 4, 6, 0, [9], 2, [1,1,0,0,0], 0),
    ("q7_n2_prof0_min", 7, 7, 0, [11], 2, [2,0,0,0,0,0], 0),
    ("q7_n2_prof1_min", 5, 7, 0, [13], 2, [1,1,0,0,0,0], 0),
    ("q7_prof0_min", 32, 7, 0, [50, 51], 3, [3,0,0,0,0,0], -3),
    ("q7_prof1_min", 20, 7, 3, [26, 51], 3, [2,1,0,0,0,0], 5),
    ("q7_prof2_min", 14, 7, 0, [36, 37], 3, [1,2,0,0,0,0], -1),
]

def eta_from(r):
    m=r['m']; q=r['q']; c=q*m-r['rho']; w=r['w']; mu=r['mu']
    eta=[0]*(q+1)
    for res in range(1,m):
        x=w[res]
        if x < c and mu[res] <= x:
            lev=(x+r['rho'])//m
            eta[lev]+=1
    Xbelow=sum(1 for res in range(m) if w[res] < c)
    eta[q]=r['d_q']-Xbelow
    return eta

def main():
    for name,m,q,rho,gens,exp_n,exp_prof,exp_W0 in CASES:
        r = eval_semigroup_gens(m,q,rho,gens)
        assert r is not None, (name,'not valid')
        assert r['n']==exp_n, (name,'n',r['n'])
        assert r['prof'][1:q]==exp_prof, (name,'profile',r['prof'])
        assert r['W0']==exp_W0, (name,'W0',r['W0'])
        eta=eta_from(r)
        n=exp_n
        Lp=sum((j-1)*exp_prof[j-1] for j in range(1,q))
        chk=rho + n*(n-1)*(q-1) - n*Lp + sum((n*(q-j)-q)*eta[j] for j in range(2,q+1))
        assert chk==r['W0'], (name,'expansion',chk,r['W0'])
        print(f"WITNESS PASS: {name}: m={m} q={q} rho={rho} gens={gens} n={r['n']} "
              f"profile={exp_prof} |L|={r['L']} d_q={r['d_q']} p_q={r['p_q']} eta={eta[2:]} W0={r['W0']}")
    print('ALL Q4..Q7 N3 AND N2 WITNESSES PASSED')
if __name__=='__main__':
    main()
