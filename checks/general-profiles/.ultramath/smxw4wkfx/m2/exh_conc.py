"""Exhaustive / heuristic search over concentrated semigroups for fixed (q,n).

S = <m, m+t_1, ..., m+t_{n-1}> U [c,inf),  c = q*m - rho, 1 <= t_i <= m-rho-1.
Concentrated <=> p_1 = n.
"""
import itertools
import sys
from fast import invariants


def eval_conc(m, q, rho, ts):
    c = q * m - rho
    gens = [m] + [m + t for t in ts]
    d = invariants(gens, c)
    if d["n"] != len(gens):
        return None
    if d["q"] != q:
        return None
    return d


def exhaustive(q, n, m_hi):
    best = None
    for m in range(n + 1, m_hi + 1):
        for rho in range(0, m):
            hi = m - rho - 1
            if hi < n - 1:
                continue
            for ts in itertools.combinations(range(1, hi + 1), n - 1):
                d = eval_conc(m, q, rho, ts)
                if d is None:
                    continue
                if best is None or d["G"] < best[0]:
                    best = (d["G"], m, rho, ts, d)
    return best


if __name__ == "__main__":
    q = int(sys.argv[1]); n = int(sys.argv[2]); m_hi = int(sys.argv[3])
    best = exhaustive(q, n, m_hi)
    if best is None:
        print("none")
    else:
        G, m, rho, ts, d = best
        print(f"q={q} n={n} m<={m_hi}: minG={G} at m={m} rho={rho} ts={ts}")
        print(f"   |L|={d['L']} D={d['D']} b_q={d['alpha_q']} W0={d['W0']} Phi={d['Phi']} G={d['G']}")
        print(f"   alpha={d['alpha']}  b={d['b']}")
