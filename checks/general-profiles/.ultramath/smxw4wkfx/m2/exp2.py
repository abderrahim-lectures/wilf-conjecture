"""Targeted search: for (q,n)=(8,8) maximise alpha_q and minimise G over concentrated
semigroups with larger m."""
import random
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

rng = random.Random(11)
q, n = 8, 8
C = comb(n+q-2, q-1)
best_alpha = None; best_G = None
for trial in range(3000):
    m = rng.randint(40, 1200)
    rho = rng.randint(0, m-1)
    w = m - rho
    if w < n: continue
    # choose t's spread over [1, w-1]
    mode = rng.randrange(3)
    if mode == 0:
        ts = sorted(rng.sample(range(1, w), n-1))
    elif mode == 1:
        lo = rng.randint(1, max(1, w//2)); hi = min(w-1, lo + rng.randint(1, max(1,w//4)))
        if hi - lo < n-1: continue
        ts = sorted(rng.sample(range(lo, hi+1), n-1))
    else:
        base = rng.randint(1, max(1, w//4))
        ts = sorted(set(min(w-1, base + rng.randint(0, 8)) for _ in range(n-1)))
        if len(ts) < n-1: continue
    d = evaluate(m, rho, ts, q, n)
    if d is None: continue
    if best_alpha is None or d["alpha_q"] > best_alpha[0]:
        best_alpha = (d["alpha_q"], m, rho, ts, d["G"], d["p_q"], d["L"], d["D"])
    if best_G is None or d["G"] < best_G[0]:
        best_G = (d["G"], m, rho, ts, d["alpha_q"], d["p_q"], d["L"], d["D"])
print("C/q =", C//q, " C =", C)
print("max alpha_q:", best_alpha)
print("min G      :", best_G)
