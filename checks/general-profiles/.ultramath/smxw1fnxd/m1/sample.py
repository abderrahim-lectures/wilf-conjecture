"""Random sampling of numerical semigroups: compute invariants and slack W0 - Phi_q(n)."""
import random
import sys
from math import comb
from ns import NS, apery


def from_gens(gens):
    """gens: list of positive ints. Build S = <gens> U [c, inf) where c = conductor of <gens>.
    Returns NS object or None."""
    gens = sorted(set(gens))
    m = gens[0]
    w = apery(gens, m)
    c = max(w) - m + 1
    if c <= 0:
        return None
    # primitives below c
    Ap = set(w)
    P = []
    for r in range(m):
        wr = w[r]
        dec = False
        for a in range(m):
            if w[a] < wr and (wr - w[a]) in Ap:
                dec = True
                break
        if not dec:
            P.append(wr)
    P = [m] + [p for p in P if p > 0]
    return NS(P, c)


def sample(m_lo, m_hi, k_lo, k_hi, trials, q_target=None, seed=0):
    rng = random.Random(seed)
    out = []
    for _ in range(trials):
        m = rng.randint(m_lo, m_hi)
        k = rng.randint(k_lo, k_hi)
        gens = [m] + sorted(rng.sample(range(m + 1, min(m * (k + 2), 6 * m) + 1), k)) if k > 0 else [m]
        try:
            S = from_gens(gens)
        except Exception:
            continue
        if S is None:
            continue
        if q_target is not None and S.q != q_target:
            continue
        out.append(S)
    return out


if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    best = {}
    cnt = 0
    for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3000):
        m = rng.randint(6, 60)
        k = rng.randint(1, min(6, m - 2))
        gens = [m] + rng.sample(range(m + 1, 4 * m), k)
        try:
            S = from_gens(gens)
        except Exception:
            continue
        if S is None or S.q < 5 or S.q > 12:
            continue
        cnt += 1
        key = S.q
        if key not in best or S.slack < best[key][0]:
            best[key] = (S.slack, S.m, S.c, S.q, S.rho, S.n, S.profile(), S.W0, S.Phi, S.Delta, S.Lp, S.dq, S.absL)
    print("semigroups:", cnt)
    for k in sorted(best):
        print(k, best[k])
