"""Search for extremal concentrated semigroups: min of G_q = W_0 - Phi_q(n).

S = <m, m+t_1, ..., m+t_{n-1}> U [c, inf),  c = q*m - rho, 1 <= t_i < m - rho.
"""
import random
import sys
from fast import invariants
from math import comb


def eval_conc(m, q, rho, ts):
    """ts sorted list of n-1 shifts; returns invariants dict or None if invalid."""
    c = q * m - rho
    gens = [m] + [m + t for t in ts]
    if any(t < 1 or t >= m - rho for t in ts):
        return None
    # check that all gens are minimal (t distinct, and no g_i in <m, others>)
    d = invariants(gens, c)
    if d["n"] != len(gens):
        return None
    return d


def search_conc(q, n, m_lo=6, m_hi=60, trials=4000, seed=1):
    rng = random.Random(seed)
    best = None
    for _ in range(trials):
        m = rng.randint(max(n + 1, m_lo), m_hi)
        rho = rng.randint(0, m - 1)
        hi = m - rho - 1
        if hi < n - 1:
            continue
        ts = sorted(rng.sample(range(1, hi + 1), n - 1))
        d = eval_conc(m, q, rho, ts)
        if d is None:
            continue
        if best is None or d["G"] < best[0]:
            best = (d["G"], m, rho, ts, d)
    return best


if __name__ == "__main__":
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    m_hi = int(sys.argv[3]) if len(sys.argv) > 3 else 60
    trials = int(sys.argv[4]) if len(sys.argv) > 4 else 2000
    best = search_conc(q, n, m_hi=m_hi, trials=trials)
    if best is None:
        print("no valid sample")
    else:
        G, m, rho, ts, d = best
        print(f"q={q} n={n}: best G={G} at m={m} rho={rho} ts={ts}")
        print(f"   |L|={d['L']} D={d['D']} b_q={d['alpha_q']} W0={d['W0']} Phi={d['Phi']}")
        print(f"   alpha={d['alpha']}")
        print(f"   b={d['b']}")
