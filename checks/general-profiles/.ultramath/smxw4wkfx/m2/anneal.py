"""Local search (hill climbing / annealing) over semigroups S = <G> U [c,inf)
with exact integer evaluation, minimising G_q = W_0 - Phi_q(n)."""
import random
import sys
from fast import invariants


def evaluate(m, rho, gens_rest, q):
    """gens_rest: list of len n-1 generators in (m, c). Returns dict or None."""
    c = q * m - rho
    if not (1 <= rho <= m - 1 or rho == 0):
        return None
    if c <= 0:
        return None
    gens = [m] + sorted(gens_rest)
    if len(set(gens)) != len(gens):
        return None
    if any(g <= m or g >= c for g in gens_rest):
        return None
    # gcd must be 1 for a numerical semigroup
    from math import gcd
    gg = 0
    for g in gens:
        gg = gcd(gg, g)
    if gg != 1:
        return None
    try:
        d = invariants(gens, c)
    except Exception:
        return None
    if d["n"] != len(gens):
        return None          # some generator is decomposable -> not minimal set
    if d["q"] != q:
        return None
    if not d["conductor_ok"] if "conductor_ok" in d else False:
        return None
    return d


def anneal(q, n, m_hi=300, iters=4000, seed=1, T0=50.0, restarts=8):
    import math
    rng = random.Random(seed)
    best_overall = None
    for r in range(restarts):
        # random start
        while True:
            m = rng.randint(n + 1, min(m_hi, n + 40))
            rho = rng.randint(0, m - 1)
            c = q * m - rho
            if c - 1 <= m:
                continue
            gens_rest = sorted(rng.sample(range(m + 1, c), n - 1))
            d = evaluate(m, rho, gens_rest, q)
            if d is not None:
                break
        cur = (d["G"], m, rho, gens_rest, d)
        for it in range(iters):
            T = T0 * (1 - it / iters) + 0.01
            m, rho, gens_rest = cur[1], cur[2], list(cur[3])
            move = rng.random()
            if move < 0.15:
                m = max(n + 1, m + rng.choice([-3, -2, -1, 1, 2, 3]))
                rho = max(0, min(m - 1, rho))
                gens_rest = [g for g in gens_rest if m < g < q * m - rho]
                if len(gens_rest) < n - 1:
                    continue
            elif move < 0.3:
                rho = min(m - 1, max(0, rho + rng.choice([-5, -2, -1, 1, 2, 5])))
            else:
                i = rng.randrange(n - 1)
                c = q * m - rho
                delta = rng.choice([-1, 1, -2, 2, -3, 3, -7, 7, -20, 20])
                gens_rest[i] += delta
                if not (m < gens_rest[i] < c):
                    continue
                if len(set(gens_rest)) != len(gens_rest):
                    continue
            gens_rest = sorted(gens_rest)
            d2 = evaluate(m, rho, gens_rest, q)
            if d2 is None:
                continue
            new = (d2["G"], m, rho, gens_rest, d2)
            if new[0] <= cur[0] or rng.random() < math.exp((cur[0] - new[0]) / T):
                cur = new
            if best_overall is None or cur[0] < best_overall[0]:
                best_overall = cur
    return best_overall


if __name__ == "__main__":
    q = int(sys.argv[1]); n = int(sys.argv[2])
    iters = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    m_hi = int(sys.argv[4]) if len(sys.argv) > 4 else 300
    best = anneal(q, n, m_hi=m_hi, iters=iters, restarts=10, seed=12345)
    if best is None:
        print("none")
    else:
        G, m, rho, gr, d = best
        print(f"q={q} n={n}: G={G} m={m} rho={rho} gens={[m]+gr}")
        print(f"  |L|={d['L']} D={d['D']} b_q={d['alpha_q']} W0={d['W0']} Phi={d['Phi']}")
        print(f"  alpha={d['alpha']}  p={d['p']}  b={d['b']}")
