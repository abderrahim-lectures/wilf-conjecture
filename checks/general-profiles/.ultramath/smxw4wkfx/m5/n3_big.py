import random, heapq
from math import comb
from search_n import wvec, valid, W0, Phi
random.seed(777)
res = {}
neg = []
for trial in range(40000):
    m = random.randint(8, 120)
    q = random.randint(4, 14)
    rho = random.choice([0,0,0, random.randint(0,m-1), random.randint(0, max(1,m//10))])
    c = q*m - rho
    # concentrated: 1 <= s1 < s2 < m - rho
    hi = m - rho
    if hi < 4: continue
    s1 = random.randint(1, hi-2); s2 = random.randint(s1+1, hi-1)
    gens = [m+s1, m+s2]
    if not valid(m, gens, rho, q): continue
    w = W0(m, gens, rho, q, 3)
    key = q
    if key not in res or w < res[key][0]: res[key] = (w, m, gens, rho, q, Phi(3,q))
    if w < 0: neg.append((w, m, gens, rho, q))
print("neg cases", len(neg))
for k in sorted(res): print(k, res[k])
print("most negative:", sorted(neg)[:12])
