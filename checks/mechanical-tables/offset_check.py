"""Exact test of the level-offset realizability criterion on Boolean band tables."""
from math import comb
from fractions import Fraction

def B(n, r): return comb(n + r - 2, r)

def phi(q, n):
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))

def iter_paths(q):
    inf = q + 1
    def rec(r, start, cur):
        if r == q + 1:
            yield tuple(cur); return
        mx = min(r, q - r + 1)
        for a in range(start, mx + 1):
            yield from rec(r + 1, a, cur + [a])
        yield from rec(r + 1, inf, cur + [inf])
    yield from rec(2, 1, [])

def beta_of(q, n, path):
    beta = {}
    for r in range(2, q + 1):
        a = path[r - 2]
        if a <= q - r + 1:
            j = r + a - 1
            beta[(j, r)] = B(n, r)
    return beta

def gap(q, n, beta):
    val = n * (n - 1) * (q - 1)
    for (j, r), v in beta.items():
        val += (n * (q - j) - q) * v
    return val - phi(q, n)

def capacity_ok(q, n, beta):
    entries = list(beta.items())
    for (u, r), bu in entries:
        for (v, s), bv in entries:
            t = r + s
            if t > q: continue
            K = min(q, u + v - 2)
            lhs = bu + bv - 1 + sum(beta.get((j, t), 0) for j in range(t, K + 1))
            if lhs > B(n, t):
                return False
    return True

def offset_feasible(q, beta):
    """Active r: (j_r, r) with A_r = j_r - r.  Feasible iff exists t in (0,1)
    with L_r(t) < U_s(t) for all active r,s where L_r=(A_r-1+t)/r, U_s=(A_s+t)/s."""
    act = []
    for (j, r) in beta:
        act.append((r, j - r))
    if not act: return True
    # constraints: L_r < U_s  <=>  (A_r - 1 + t)/r < (A_s + t)/s
    # <=> s*A_r - s + s t < r*A_s + r t
    # <=> (s - r) t < r A_s - s A_r + s
    lo = Fraction(0); hi = Fraction(1)
    lo_open = True; hi_open = True
    def tighten_lt(coef, rhs):
        # coef * t < rhs  (strict)
        nonlocal lo, hi, lo_open, hi_open
        if coef == 0:
            return rhs > 0
        if coef > 0:
            b = Fraction(rhs, coef)
            if b < hi: hi = b; hi_open = True
        else:
            b = Fraction(rhs, coef)
            if b > lo: lo = b; lo_open = True
        return True
    actU = act + [(1, 0)]
    for (r, Ar) in act:
        for (s, As) in actU:
            # (s-r) t < r As - s Ar + s
            if not tighten_lt(s - r, r*As - s*Ar + s):
                return False
    # also t in (0,1)
    if lo > hi: return False
    if lo == hi: return False  # strict everywhere; check if any non-strict could allow: all constraints strict so open
    return True

if __name__ == '__main__':
    for q in range(8, 14):
        paths = list(iter_paths(q))
        stats = {}
        for n in range(2, q + 1):
            neg = c_ok = o_ok = both = 0
            for p in paths:
                beta = beta_of(q, n, p)
                g = gap(q, n, beta)
                if g < 0:
                    neg += 1
                    co = capacity_ok(q, n, beta)
                    oo = offset_feasible(q, beta)
                    c_ok += co; o_ok += oo; both += (co and oo)
            stats[n] = (neg, c_ok, o_ok, both)
        print(f"q={q} paths={len(paths)}")
        for n,(neg,c_ok,o_ok,both) in stats.items():
            if neg: print(f"  n={n}: neg={neg} surv(C)={c_ok} surv(offset)={o_ok} surv(both)={both}")
