#!/usr/bin/env python3
"""From-definitions verification of the exact-minimum witnesses at q=6,n=3.
Uses witness_eval.py (exact Dijkstra Apéry computation, exact min-plus mu).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from witness_eval import eval_semigroup_gens

CASES = [
    # name, m, q, rho, [generators > m], expected n, expected profile p_1..p_5, expected W0
    ("prof0_min", 23, 6, 0, [39, 40], 3, [3,0,0,0,0], -3),
    ("prof0_min_alt", 26, 6, 0, [44, 45], 3, [3,0,0,0,0], -3),
    ("prof1_min", 23, 6, 8, [36, 38], 3, [2,1,0,0,0], 2),
    ("prof2_min", 19, 6, 8, [30, 31], 3, [1,2,0,0,0], -1),
]

def eta_from(r):
    m=r['m']; q=r['q']; c=q*m-r['rho']; w=r['w']; mu=r['mu']
    eta=[0]*(q+1)
    for res in range(1,m):
        x=w[res]
        if x < c and mu[res] <= x:  # decomposable Apéry element below c
            lev=(x+r['rho'])//m
            eta[lev]+=1
    # level-q decomposable Apéry elements: X_q\P = d_q - |X cap [0,c)|
    Xbelow=sum(1 for res in range(m) if w[res] < c)
    eta[q]=r['d_q']-Xbelow
    return eta

def main():
    for name,m,q,rho,gens,exp_n,exp_prof,exp_W0 in CASES:
        r = eval_semigroup_gens(m,q,rho,gens)
        assert r is not None, (name,'not a valid semigroup of depth q with primitive set')
        assert r['n']==exp_n, (name,'n',r['n'])
        assert r['prof'][1:q]==exp_prof, (name,'profile',r['prof'])
        assert r['W0']==exp_W0, (name,'W0',r['W0'])
        eta=eta_from(r)
        # profile expansion identity
        a=exp_prof[0]-1; b=exp_prof[1]
        chk=rho + 3*((q-1)*a+(q-2)*b) + sum((3*(q-j)-q)*eta[j] for j in range(2,q+1))
        assert chk==r['W0'], (name,'expansion',chk,r['W0'])
        print(f"WITNESS PASS: {name}: m={m} rho={rho} gens={gens} n={r['n']} "
              f"profile={exp_prof} |L|={r['L']} d_q={r['d_q']} eta={eta[2:]} W0={r['W0']}")
    print('ALL Q6N3 WITNESSES PASSED')

if __name__=='__main__':
    main()
