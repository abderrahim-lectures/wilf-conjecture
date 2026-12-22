import random
from fast import invariants
from math import comb

def R_of(d):
    q,n = d["q"], d["n"]
    C = sum(d["alpha"][:q])
    return (n-1)*C - q*d["alpha_q"] + comb(n+q-3, q-1)

rng = random.Random(5)
best = {}
for trial in range(400):
    q, n = 8, 8
    m = rng.randint(120, 900)
    rho = rng.choice([m-1, m-2, m-3, rng.randint(max(0,m-60), m-1)])
    w = m - rho
    lo = max(1, int(m/6)+1); hi = 2*m//5
    if hi - lo < n-1: continue
    ts = sorted(rng.sample(range(lo, hi+1), n-1))
    gens = [m] + [m+t for t in ts]
    c = q*m - rho
    try:
        d = invariants(gens, c)
    except Exception:
        continue
    if d["n"] != n or d["q"] != q: continue
    key = (q,n)
    R = R_of(d)
    if key not in best or (d["G"], R) < (best[key][0], best[key][1]):
        best[key] = (d["G"], R, m, rho, ts, d["alpha"], d["alpha_q"], d["p_q"], d["L"])
for k,v in best.items():
    print(k, "G=",v[0], "R=",v[1], "m=",v[2], "rho=",v[3], "ts=",v[4])
    print("   alpha=",v[5], "alpha_q=",v[6], "p_q=",v[7], "L=",v[8])
