import random
from math import comb
from general_model import levels

def W0(m, gens, rho, q, n):
    L, dist = levels(m, gens, rho)
    S = 0; Aq = 0
    for l in L:
        if l is None: continue
        if l <= q: Aq += 1
        if l < q: S += q - l
    return n*S - q*Aq + rho

def Phi(n,q): return n*n - comb(n+q-2, q-1)

random.seed(4242)
best = {}
for trial in range(20000):
    m = random.randint(4, 70)
    q = random.randint(4, 12)
    rho = random.randint(0, m-1)
    c = q*m - rho
    gens = sorted(random.sample(range(m+1, c), 2))
    if gens[0] % m == 0: continue
    w = W0(m, gens, rho, q, 3)
    key = q
    if key not in best or w < best[key][0]:
        best[key] = (w, m, gens, rho, Phi(3,q))
for k in sorted(best): print(k, best[k])
