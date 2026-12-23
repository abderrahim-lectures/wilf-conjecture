#!/usr/bin/env python3
"""Robust exact rational feasible point in affine dual space."""
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
import sympy as sp


def rref_param(rows, rhs, d):
    """Solve rows t = rhs over Q.  Return (consistent, t0, W) where
    t = t0 + W s, s free vector of dimension d2."""
    A = sp.Matrix([[sp.Rational(c.numerator, c.denominator) for c in row] for row in rows])
    b = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in rhs])
    if len(rows) == 0:
        return True, [F(0)] * d, [[F(1) if i == j else F(0) for i in range(d)]
                                  for j in range(d)]
    aug = A.row_join(b)
    rref, piv = aug.rref()
    if d in piv:
        return False, None, None
    free = [j for j in range(d) if j not in piv]
    part = [F(0)] * d
    for ri, pcol in enumerate(piv):
        if pcol < d:
            part[pcol] = F(int(rref[ri, d].p), int(rref[ri, d].q))
    W = []
    for fj in free:
        vec = [F(0)] * d
        vec[fj] = F(1)
        for ri, pcol in enumerate(piv):
            if pcol < d:
                val = -rref[ri, fj]
                vec[pcol] = F(int(val.p), int(val.q))
        W.append(vec)
    return True, part, W


def find_feasible_rec(ineq, d, depth=0):
    """ineq: list[(coeff list dim d, rhs F)].  Find rational t with A t <= b."""
    # remove identically-zero rows
    clean = []
    for coeff, b in ineq:
        if all(c == 0 for c in coeff):
            if b < 0:
                return None
            continue
        clean.append((coeff, b))
    if d == 0:
        return [] if all(b >= 0 for c, b in clean) else None
    A = np.array([[float(c) for c in coeff] for coeff, b in clean])
    b = np.array([float(bb) for coeff, bb in clean])
    # Chebyshev LP: maximize eps with A t + eps <= b
    A2 = np.hstack([A, np.ones((len(b), 1))])
    c2 = np.zeros(d + 1); c2[-1] = -1
    res = linprog(c2, A_ub=A2, b_ub=b,
                  bounds=[(None, None)] * d + [(0, None)], method='highs')
    if not res.success:
        return None
    tstar = res.x[:d]
    eps = res.x[-1]
    # try direct rationalization
    for den in (10**3, 10**6, 10**9, 10**12, 10**15):
        tq = [F(float(x)).limit_denominator(den) for x in tstar]
        if all(sum(coeff[j] * tq[j] for j in range(d)) <= bb for coeff, bb in clean):
            return tq
    # identify active constraints at Chebyshev optimum
    slacks = [bb - sum(coeff[j] * F(float(tstar[j])).limit_denominator(10**12)
                       for j in range(d)) for coeff, bb in clean]
    # use float slacks instead
    sl = b - A @ tstar
    idxs = sorted(range(len(clean)), key=lambda i: sl[i])
    for nt in (2, 5, 10, 20, 50):
        ntake = min(len(idxs), max(d + 2, nt))
        active = [i for i in idxs[:ntake] if sl[i] < 1e-6]
        # try to use all active as equalities; if inconsistent, try subsets
        for drop in range(0, min(4, len(active) + 1)):
            act = active[:len(active) - drop] if drop else active
            if len(act) == 0:
                continue
            ok, part, W = rref_param([clean[i][0] for i in act],
                                     [clean[i][1] for i in act], d)
            if not ok:
                continue
            d2 = len(W)
            # substitute t = part + sum_s W[s] * u_s into all inequalities
            newineq = []
            for coeff, bb in clean:
                # coeff . part + sum_s (coeff . W[s]) u_s <= bb
                c0 = sum(coeff[j] * part[j] for j in range(d))
                nc = [sum(coeff[j] * W[s][j] for j in range(d)) for s in range(d2)]
                newineq.append((nc, bb - c0))
            # recursion
            u = find_feasible_rec(newineq, d2, depth + 1)
            if u is not None:
                t = part[:]
                for s in range(d2):
                    for j in range(d):
                        t[j] += W[s][j] * u[s]
                if all(sum(coeff[j] * t[j] for j in range(d)) <= bb
                       for coeff, bb in clean):
                    return t
    # last resort: try random objectives to hit vertices
    import random, itertools
    rng = random.Random(999 + depth)
    for attempt in range(10):
        g = np.array([rng.uniform(-1, 1) for _ in range(d)])
        r2 = linprog(g, A_ub=A, b_ub=b, bounds=[(None, None)] * d, method='highs')
        if not r2.success:
            continue
        ts = r2.x
        sl2 = b - A @ ts
        act = [i for i in range(len(clean)) if sl2[i] < 1e-7]
        if len(act) < d:
            continue
        # greedily pick independent rows by exact rank
        chosen = []; rows = []; rhs = []
        for i in act:
            trial_rows = rows + [clean[i][0]]
            if len(trial_rows) <= d:
                # check independence via rref on coefficients alone maybe
                M = sp.Matrix([[sp.Rational(c.numerator, c.denominator) for c in r]
                               for r in trial_rows])
                if M.rank() == len(trial_rows):
                    rows = trial_rows; rhs.append(clean[i][1]); chosen.append(i)
                if len(rows) == d:
                    ok, part, W = rref_param(rows, rhs, d)
                    if ok and len(W) == 0:
                        if all(sum(coeff[j] * part[j] for j in range(d)) <= bb
                               for coeff, bb in clean):
                            return part
    return None


def find_feasible(aff, nm=None):
    return find_feasible_rec(aff['ineq'], aff['d'])
