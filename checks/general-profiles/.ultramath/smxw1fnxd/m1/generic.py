"""Explore 'generic' semigroups: choose q, n, profile levels, alpha=rho/m and offsets delta/m."""
import random
from fractions import Fraction
from ns import NS, apery

def build(q, levels, alpha, ts, scale=1, verbose=False):
    """levels: list of levels u_i (i=1..n-1); alpha=Fraction in [0,1); ts: list of Fractions in the
    allowed delta ranges (in units of m).  Returns NS object."""
    m = alpha.denominator * (ts[0].denominator if ts else 1)
    for t in ts:
        m = m * t.denominator // __import__('math').gcd(m, t.denominator)
    m *= scale
    rho = int(alpha * m)
    c = q * m - rho
    gens = [m]
    for u, t in zip(levels, ts):
        b = u * m + int(t * m)
        if b >= m:
            gens.append(b)
    gens = sorted(set(gens))
    return NS(gens, c)

def rand_ts(levels, alpha, rng):
    ts = []
    for u in levels:
        if u == 1:
            lo, hi = Fraction(0), 1 - alpha
        else:
            lo, hi = -alpha, 1 - alpha
        # random rational with denominator ~ 997
        x = lo + (hi - lo) * Fraction(rng.randint(1, 996), 997)
        ts.append(x)
    return ts

if __name__ == '__main__':
    import sys
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    qmin, qmax = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (7, 12)
    nmin, nmax = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (2, 5)
    trials = int(sys.argv[6]) if len(sys.argv) > 6 else 200
    best = {}
    for _ in range(trials):
        q = rng.randint(qmin, qmax)
        n = rng.randint(nmin, nmax)
        levels = [rng.randint(1, q - 1) for _ in range(n - 1)]
        den = rng.choice([2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 20])
        alpha = Fraction(rng.randint(0, den - 1), den)
        ts = rand_ts(levels, alpha, rng)
        try:
            S = build(q, levels, alpha, ts, scale=rng.choice([1, 1, 1, 2]))
        except Exception:
            continue
        if S.q != q:
            continue
        key = (S.q, S.n)
        val = S.slack
        if key not in best or val < best[key][0]:
            best[key] = (val, S.Delta, S.rho, S.Lp, S.profile(), S.m, S.c, levels, alpha, ts)
    for k in sorted(best):
        v = best[k]
        print("q=%d n=%d minslack=%d delta=%d rho=%d Lp=%d prof=%s m=%d c=%d levels=%s alpha=%s" % (k[0],k[1],v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7],v[8]))
