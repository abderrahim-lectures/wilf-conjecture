#!/usr/bin/env python3
"""Independent exact audit of the Boolean-band strengthening computation.

Reimplements, from the definitions in results/general-profiles.md and
results/key-lemma.md, the Boolean activation tables of the normalized band
system, the strong gap, the pairwise capacity inequality (C), and the
pure-power carry condition (PP).  Exact integer/rational arithmetic only.
"""
from math import comb
from fractions import Fraction as F
import json, os, sys


def B(n, r):
    return comb(n + r - 2, r)


def phi(q, n):
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))


def iter_paths(q):
    """All nondecreasing activation sequences a_2,...,a_q with
    1 <= a_r <= min(r, q-r+1), or a_r = q+1 (inactive)."""
    inf = q + 1

    def rec(r, start, cur):
        if r == q + 1:
            yield tuple(cur)
            return
        mx = min(r, q - r + 1)
        for a in range(start, mx + 1):
            yield from rec(r + 1, a, cur + [a])
        yield from rec(r + 1, inf, cur + [inf])

    yield from rec(2, 1, [])


def entries(q, n, path):
    """Nonzero beta entries (j, r, value) of the Boolean activation table."""
    out = []
    for r in range(2, q + 1):
        a = path[r - 2]
        if a <= q - r + 1:
            j = r + a - 1
            out.append((j, r, B(n, r)))
    return out


def strong_gap(q, n, ent):
    val = n * (n - 1) * (q - 1)
    for (j, r, v) in ent:
        val += (n * (q - j) - q) * v
    return val - phi(q, n)


def capacity_violations(q, n, ent):
    """All ordered pairs of positive strata violating (C), with lhs and cap."""
    beta = {(j, r): v for (j, r, v) in ent}
    bad = []
    for (u, r, bu) in ent:
        for (v, s, bv) in ent:
            t = r + s
            if t > q:
                continue
            K = min(q, u + v - 2)
            lhs = bu + bv - 1 + sum(beta.get((j, t), 0) for j in range(t, K + 1))
            cap = B(n, t)
            if lhs > cap:
                bad.append(((u, r), (v, s), lhs, cap))
    return bad


# ---------- exact 2-variable Fourier--Motzkin feasibility for (PP) ----------

def pp_feasible(q, path):
    """Check feasibility of 0<=s<1, 0<u, u+s<1, and
    k_r <= r*u+s < k_r+1 for all active degrees r (k_r=a_r-1).
    Returns (bool, witness (u,s) or None).  All Fraction arithmetic."""
    # Constraints a*u + b*s <= c ; strict flag
    cons = [
        (F(0), F(-1), F(0), False),   # s >= 0  -> -s <= 0
        (F(0), F(1), F(1), True),     # s < 1  -> s < 1
        (F(-1), F(0), F(0), True),    # u > 0  -> -u < 0
        (F(1), F(1), F(1), True),     # u + s < 1
    ]
    for r in range(2, q + 1):
        a = path[r - 2]
        if a <= q - r + 1:
            k = a - 1
            # k <= r u + s  -> -r u - s <= -k
            cons.append((F(-r), F(-1), F(-k), False))
            # r u + s < k+1
            cons.append((F(r), F(1), F(k + 1), True))

    # Eliminate s: each constraint with b>0 gives s <= (c - a u)/b (strict if flag)
    # with b<0 gives s >= (c - a u)/b (division flips: if b<0, a u + b s <= c -> s >= (c - a u)/b)
    lowers = []  # s >= (c - a u)/b, b<0, strict flag
    uppers = []  # s <= (c - a u)/b, b>0
    uonly = []
    for (a, b, c, st) in cons:
        if b == 0:
            uonly.append((a, c, st))
        elif b > 0:
            uppers.append((F(-a, b), F(c, b), st))   # s <= p*u + q
        else:
            lowers.append((F(-a, b), F(c, b), st))   # s >= p*u + q

    # For every lower <= upper: (pl,ql) <= (pu,qu) -> (pl-pu)u <= qu-ql
    ucons = list(uonly)
    for (pl, ql, sl) in lowers:
        for (pu, qu, su) in uppers:
            # pl*u + ql <= pu*u + qu
            ucons.append((pl - pu, qu - ql, sl or su))

    # 1D feasibility in u: A*u <= C, strict flag.
    lo = None   # (value, strict)
    hi = None
    for (A, C, st) in ucons:
        if A == 0:
            if C < 0 or (C == 0 and st):
                return False, None
        elif A > 0:
            cand = (C / A, st)
            if hi is None or cand[0] < hi[0] or (cand[0] == hi[0] and cand[1] and not hi[1]):
                hi = cand
        else:
            # A<0: u >= C/A (flip direction); strictness stays strict for strict
            cand = (C / A, st)
            if lo is None or cand[0] > lo[0] or (cand[0] == lo[0] and cand[1] and not lo[1]):
                lo = cand

    def ok_interval(l, h):
        if l is None or h is None:
            return True
        if l[0] < h[0]:
            return True
        if l[0] > h[0]:
            return False
        # equal endpoints: feasible iff neither side strict
        return not (l[1] or h[1])

    if not ok_interval(lo, hi):
        return False, None

    # pick a rational u, then s in its interval
    if lo is None and hi is None:
        u = F(0)  # but u>0 constraint is present, so lo/hi not None
    elif lo is None:
        u = hi[0] - 1
    elif hi is None:
        u = lo[0] + 1
    else:
        if lo[0] < hi[0]:
            u = (lo[0] + hi[0]) / 2
        else:
            u = lo[0]
    # recompute s bounds at this u
    sl = None
    sh = None
    for (p, qq, st) in lowers:
        val = p * u + qq
        cand = (val, st)
        if sl is None or cand[0] > sl[0] or (cand[0] == sl[0] and cand[1] and not sl[1]):
            sl = cand
    for (p, qq, st) in uppers:
        val = p * u + qq
        cand = (val, st)
        if sh is None or cand[0] < sh[0] or (cand[0] == sh[0] and cand[1] and not sh[1]):
            sh = cand
    if not ok_interval(sl, sh):
        return False, None
    if sl is None:
        s = sh[0] - 1
    elif sh is None:
        s = sl[0] + 1
    elif sl[0] < sh[0]:
        s = (sl[0] + sh[0]) / 2
    else:
        s = sl[0]
    # verify
    assert 0 <= s < 1 and u > 0 and u + s < 1
    for r in range(2, q + 1):
        a = path[r - 2]
        if a <= q - r + 1:
            k = a - 1
            assert k <= r * u + s < k + 1
    return True, (u, s)


def main():
    out = {}
    summary = []
    for q in range(8, 13):
        paths = list(iter_paths(q))
        summary.append(f"q={q} paths={len(paths)}")
        for n in range(2, q + 1):
            neg = []
            for p in paths:
                ent = entries(q, n, p)
                g = strong_gap(q, n, ent)
                if g < 0:
                    badC = capacity_violations(q, n, ent)
                    feas, wit = pp_feasible(q, p)
                    neg.append(dict(path=list(p), gap=g, C_ok=(len(badC) == 0),
                                    C_violations=[[list(a), list(b), l, c] for a, b, l, c in badC[:3]],
                                    PP_feasible=feas, PP_witness=[str(wit[0]), str(wit[1])] if wit else None))
            out[f"{q},{n}"] = dict(q=q, n=n, npaths=len(paths), negative=neg)
            summary.append(f"q={q} n={n}: neg={len(neg)} "
                           f"C_survivors={sum(1 for x in neg if x['C_ok'])} "
                           f"PP_feasible_neg={sum(1 for x in neg if x['PP_feasible'])}")
            for x in neg:
                if x['C_ok']:
                    summary.append(f"   C-survivor gap={x['gap']} PP={x['PP_feasible']} "
                                   f"wit={x['PP_witness']} path={tuple(x['path'])}")
    out['summary'] = summary
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boolean_audit.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print('\n'.join(summary))


if __name__ == '__main__':
    main()
