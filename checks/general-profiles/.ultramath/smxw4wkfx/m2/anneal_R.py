"""Minimise the truncation defect R_q = (n-1)*C_{q-1} - q*alpha_q + C(n+q-3,q-1)
over concentrated / general semigroups, for fixed (q,n).

R_q >= 0 for all S of depth q with p_{q-1}=0 would close the range by induction on q.
"""
import random
import sys
from math import comb, gcd
from fast import invariants


def R_of(d):
    q, n = d["q"], d["n"]
    C = sum(d["alpha"][:q])            # sum_{i<=q-1} alpha_i = m - |X_q|
    H = d["alpha_q"]
    assert C + H + d["p_q"] == d["m"], (C, H, d["p_q"], d["m"])
    return (n - 1) * C - q * H + comb(n + q - 3, q - 1)


def evaluate(m, rho, gens_rest, q, n):
    c = q * m - rho
    gens = [m] + sorted(gens_rest)
    if len(set(gens)) != len(gens) or any(g <= m or g >= c for g in gens_rest):
        return None
    g0 = 0
    for g in gens:
        g0 = gcd(g0, g)
    if g0 != 1:
        return None
    try:
        d = invariants(gens, c)
    except Exception:
        return None
    if d["n"] != n or d["q"] != q:
        return None
    return d


def anneal_R(q, n, m_hi=200, iters=2500, restarts=8, seed=7, T0=30.0):
    import math
    rng = random.Random(seed)
    best = None
    for _ in range(restarts):
        while True:
            m = rng.randint(n + 1, min(m_hi, max(n + 6, 3 * n)))
            rho = rng.randint(0, m - 1)
            c = q * m - rho
            if c - 1 <= m:
                continue
            gr = sorted(rng.sample(range(m + 1, c), n - 1))
            d = evaluate(m, rho, gr, q, n)
            if d is not None:
                break
        cur = (R_of(d), m, rho, gr, d)
        for it in range(iters):
            T = T0 * (1 - it / iters) + 0.01
            m, rho, gr = cur[1], cur[2], list(cur[3])
            x = rng.random()
            if x < 0.2:
                m = max(n + 1, m + rng.choice([-3, -1, 1, 3]))
                rho = max(0, min(m - 1, rho))
                gr = [g for g in gr if m < g < q * m - rho]
                if len(gr) < n - 1:
                    continue
            elif x < 0.4:
                rho = min(m - 1, max(0, rho + rng.choice([-20, -3, -1, 1, 3, 20])))
            else:
                i = rng.randrange(n - 1)
                c = q * m - rho
                gr[i] += rng.choice([-2, -1, 1, 2, -1, 1, -5, 5, -17, 17])
                if not (m < gr[i] < c) or len(set(gr)) != len(gr):
                    continue
            gr = sorted(gr)
            d2 = evaluate(m, rho, gr, q, n)
            if d2 is None:
                continue
            new = (R_of(d2), m, rho, gr, d2)
            if new[0] <= cur[0] or rng.random() < math.exp((cur[0] - new[0]) / T):
                cur = new
            if best is None or cur[0] < best[0]:
                best = cur
    return best


if __name__ == "__main__":
    q = int(sys.argv[1]); n = int(sys.argv[2])
    iters = int(sys.argv[3]) if len(sys.argv) > 3 else 2500
    m_hi = int(sys.argv[4]) if len(sys.argv) > 4 else 150
    best = anneal_R(q, n, m_hi=m_hi, iters=iters)
    if best is None:
        print("none")
    else:
        R, m, rho, gr, d = best
        print(f"q={q} n={n}: min R_q={R} at m={m} rho={rho} gens={[m]+gr}")
        print(f"  |X_q|={d['alpha_q']+d['p_q']} alpha_q={d['alpha_q']} p_q={d['p_q']} "
              f"|L|={d['L']} G={d['G']}")
        print(f"  alpha={d['alpha']}")
