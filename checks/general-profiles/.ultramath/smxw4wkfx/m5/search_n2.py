import sys
from math import comb
import ns

def profile_of(m, gens, c, rho, Pbelow):
    q = -(-c//m)
    def lev(z): return (z+rho)//m
    p = [0]*(q+2)
    for z in Pbelow:
        p[lev(z)] += 1
    return p

def analyze(m, gens, c):
    r = ns.invariants(m, gens, c)
    r['prof'] = profile_of(m, gens, c, r['rho'], r['Pbelow'])
    return r

best = {}
for m in range(3, 41):
    for x in range(m+1, 9*m):
        if x % m == 0: continue
        base = ns.apery(m, [x, m])
        mx = max([d for d in base if d < float('inf')], default=0)
        for c in range(x+1, mx+1):
            t = c-1
            if base[t % m] <= t: continue   # c-1 in <m,x>
            try:
                r = analyze(m, [x], c)
            except ValueError:
                continue
            if r['n'] != 2: continue
            q, rho = r['q'], r['rho']
            prof = r['prof']
            if prof[q-1] != 0: continue
            if q not in best or r['G'] < best[q]['G']:
                best[q] = dict(G=r['G'], m=m, x=x, c=c, rho=rho, prof=prof, W0=r['W0'], Phi=r['Phi'])
print("n=2 non-concentrated (p_{q-1}=0) minima by q (m<=40, x<9m):")
for q in sorted(best):
    print(q, best[q])
