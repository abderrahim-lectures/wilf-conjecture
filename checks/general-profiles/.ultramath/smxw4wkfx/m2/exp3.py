"""Annealed maximisation of alpha_q over concentrated semigroups (q,n)."""
import random, math, sys
from math import comb, gcd
from fast import invariants

def evaluate(m, rho, ts, q, n):
    c = q*m - rho
    gens = [m] + [m+t for t in ts]
    if any(t < 1 or t >= m - rho for t in ts) or len(set(ts)) != len(ts):
        return None
    g0 = 0
    for g in gens: g0 = gcd(g0, g)
    if g0 != 1: return None
    try:
        d = invariants(gens, c)
    except Exception:
        return None
    if d["n"] != n or d["q"] != q: return None
    return d

def run(q, n, iters=4000, restarts=6, seed=3, m_hi=3000):
    rng = random.Random(seed)
    best = None
    for _ in range(restarts):
        m = rng.randint(2*n+2, min(m_hi, 400))
        rho = rng.randint(0, m-1); w = m - rho
        if w < n: continue
        ts = sorted(rng.sample(range(1, w), n-1))
        d = evaluate(m, rho, ts, q, n)
        if d is None: continue
        cur = (d["alpha_q"], m, rho, ts, d["G"])
        for it in range(iters):
            T = 20.0*(1-it/iters)+0.05
            m, rho, ts = cur[1], cur[2], list(cur[3])
            x = rng.random()
            if x < 0.25:
                m = max(2*n+2, m + rng.choice([-40,-7,-1,1,7,40,200]))
                rho = max(0, min(m-1, rho))
                ts = [t for t in ts if 1 <= t < m - rho]
                if len(ts) < n-1: continue
            elif x < 0.5:
                rho = max(0, min(m-1, rho + rng.choice([-30,-3,-1,1,3,30])))
                ts = [t for t in ts if 1 <= t < m - rho]
                if len(ts) < n-1: continue
            else:
                i = rng.randrange(n-1)
                lim = m - rho
                ts[i] += rng.choice([-20,-5,-1,1,5,20])
                if not (1 <= ts[i] < lim) or len(set(ts)) != len(ts): continue
            ts = sorted(ts)
            d2 = evaluate(m, rho, ts, q, n)
            if d2 is None: continue
            new = (d2["alpha_q"], m, rho, ts, d2["G"])
            if new[0] >= cur[0] or rng.random() < math.exp((new[0]-cur[0])/T):
                cur = new
            if best is None or cur[0] > best[0]:
                best = cur
    return best

if __name__ == "__main__":
    q, n = int(sys.argv[1]), int(sys.argv[2])
    b = run(q, n)
    C = comb(n+q-2, q-1)
    print(f"q={q} n={n}: max alpha_q={b[0]}  (C/q={C/q:.1f}) at m={b[1]} rho={b[2]} ts={b[3]} G={b[4]}")
