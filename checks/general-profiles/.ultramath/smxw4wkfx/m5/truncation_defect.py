"""Check the truncation defect R_q = (n-1)A_{q-1} - q*alpha_q + C(n+q-3,q-1) for small n."""
import random, heapq
from math import comb
from search_n import wvec, valid, W0, Phi

def stats(m, gens, rho, q, n):
    dist = wvec(m, list(gens))
    A = [0]*(q+2)
    for d in dist:
        if d == float('inf'): continue
        l = (d + rho)//m
        if l <= q: A[l] += 1
    # cumulative
    Acum = []; s = 0
    for j in range(q+1):
        s += A[j]; Acum.append(s)
    Aqm1 = Acum[q-1]; Aq = Acum[q]
    alphaq = Aq - Aqm1
    R = (n-1)*Aqm1 - q*alphaq + comb(n+q-3, q-1)
    return R, Acum, A

random.seed(31337)
for ngen in [2, 3, 4]:
    n = ngen+1
    worst = None; neg = 0; tot = 0
    for trial in range(4000):
        q = random.randint(5, 14)
        m = random.randint(6, 60)
        rho = random.choice([0,0,random.randint(0,m-1)])
        c = q*m - rho
        if c <= m + ngen + 2: continue
        ks = sorted(random.randint(1, min(q-1, 3)) for _ in range(ngen))
        gens = []
        ok = True
        for k in ks:
            lo = max(k*m - rho, m+1); hi = min((k+1)*m - rho, c-1)
            if hi <= lo: ok = False; break
            gens.append(random.randint(lo, hi-1))
        if not ok: continue
        gens = sorted(set(gens))
        if len(gens) != ngen: continue
        if not valid(m, gens, rho, q): continue
        R, Acum, A = stats(m, gens, rho, q, n)
        tot += 1
        if worst is None or R < worst[0]: worst = (R, m, gens, rho, q, n, Acum)
        if R < 0: neg += 1
    print("n=%d tested %d : negative R_q count = %d ; worst = %s" % (n, tot, neg, worst))
