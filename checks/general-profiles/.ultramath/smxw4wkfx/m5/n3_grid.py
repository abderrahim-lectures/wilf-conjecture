"""Structured search: rho=0, concentrated n=3, x_i=m+s_i; grid over sigma=s/m, and m=sizes."""
from fractions import Fraction as F
from math import comb
from search_n import wvec, valid, W0, Phi

res = {}
best_examples = {}
for t in range(2, 31):
    for p in range(1, t):
        if __import__('math').gcd(p,t) != 1: continue
        for L in [1,2,3,5,8]:
            m = t*L
            s1 = p*L
            for ds in [1,2,3]:
                s2 = s1 + ds
                if s2 >= m: continue
                gens = [m+s1, m+s2]
                if __import__('math').gcd(gens[0], gens[1]) != 1 and False: pass
                for q in range(4, 17):
                    rho = 0
                    if not valid(m, gens, rho, q): continue
                    w = W0(m, gens, rho, q, 3)
                    if q not in res or w < res[q][0]:
                        res[q] = (w, m, gens, rho, Phi(3,q), F(s1,m))
for q in sorted(res): print(q, res[q])
