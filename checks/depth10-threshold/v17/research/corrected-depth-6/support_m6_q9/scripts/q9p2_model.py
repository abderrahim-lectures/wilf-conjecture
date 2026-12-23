#!/usr/bin/env python3
"""Shared exact model for the q=9, n=3, support-{1,2} profile (1,2,0^6)
CAD bad-strata exclusion.

Everything here is exact Python int / fractions.Fraction.  The records in
work/bad_q9_p2_smallrho.jsonl were produced by the exact CAD collector
(scripts/recollect_bad.py); this module re-derives their signs in exact
arithmetic.
"""
from fractions import Fraction as F
from math import gcd
import os, sys, json

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import cad_support_exact as CAD

Q = 9
TMAX = F(1, 3)


def make_hyp():
    """Full 3D hyperplane list (A,B,C,D) meaning A*alpha + B*x + C*y = D,
    and the CAD setup dict."""
    setup, run_profile, cells_fn = CAD.make_cad(Q, TMAX)
    S = setup(2)
    facets = S['facets']
    ah = [h for h in S['H'] if h[0] != 0]
    lines = S['lines']
    hyp = list(facets) + list(ah) + [(0, a, b, c) for (a, b, c) in lines]
    return hyp, S


def load_records(path):
    return [json.loads(l) for l in open(path)]


def rec_point(rec):
    return (F(*rec['alpha']), F(*rec['x']), F(*rec['y']))


def sign_constraints(rec, hyp):
    """Sorted list of (h, s), s in {+1,-1,0}: exact sign of
    A*alpha+B*x+C*y-D at the record's sample point p."""
    p = rec_point(rec)
    out = set()
    for h in hyp:
        A, B, C, D = h
        v = A * p[0] + B * p[1] + C * p[2] - D
        s = 1 if v > 0 else (-1 if v < 0 else 0)
        out.add((h, s))
    return sorted(out)


def in_closure(pt, cons):
    al, x, y = pt
    for (h, s) in cons:
        A, B, C, D = h
        v = A * al + B * x + C * y - D
        if s > 0 and v < 0:
            return False
        if s < 0 and v > 0:
            return False
        if s == 0 and v != 0:
            return False
    return True


def pinch_mode(rec, cons):
    """The alpha=0 footprint of every bad stratum is a single point,
    (0,0) ('zero') or (1/2,1/2) ('half')."""
    if in_closure((F(0), F(0), F(0)), cons):
        return 'zero'
    if in_closure((F(0), F(1, 2), F(1, 2)), cons):
        return 'half'
    return 'other'


def coeffs(A, B, C, D, rho, mode):
    """Integer tuple (c0, cm, cp, cq, den) with

        A*alpha + B*x + C*y - D = (c0 + cm*m + cp*p + cq*q) / (den*m)

    after substituting alpha=rho/m, x=u/m, y=v/m and
      mode 'zero': (p,q) = (u,v);
      mode 'half': (p,q) = (2u-m, 2v-m), so u=(m+p)/2, v=(m+q)/2.
    The closure constraint sign*(...)>=(=)0 is sign*(c0+cm*m+cp*p+cq*q)>=(=)0."""
    if mode == 'zero':
        return (A * rho, -D, B, C, 1)
    elif mode == 'half':
        return (2 * A * rho, B + C - 2 * D, B, C, 2)
    raise ValueError(mode)


def dual_rows(cons, rho, mode):
    """Return (rows, bs): integer triples rows and integers bs such that
    every closure point z=(m,p,q) satisfies rows[i].z <= bs[i].
    Last row encodes m >= 183: (-1,0,0).z <= -183."""
    rows = []
    bs = []
    for (h, s) in cons:
        A, B, C, D = h
        c0, cm, cp, cq, den = coeffs(A, B, C, D, rho, mode)
        if s == 0:
            rows.append((cm, cp, cq))
            bs.append(-c0)
            rows.append((-cm, -cp, -cq))
            bs.append(c0)
        else:
            rows.append((-s * cm, -s * cp, -s * cq))
            bs.append(s * c0)
    rows.append((-1, 0, 0))
    bs.append(-183)
    return rows, bs


def strict_m_feasible(cons, rho, mode, p, q):
    """Does there exist an integer m >= 183 satisfying ALL strict/equality
    constraints of the relatively open stratum?

    s != 0: s*(c0+cm*m+cp*p+cq*q) >= 1  (strict integer inequality)
    s == 0: c0+cm*m+cp*p+cq*q == 0
    mode 'half' also requires m == p (mod 2) and m == q (mod 2)."""
    if mode == 'half' and ((p - q) & 1):
        return False
    lo = F(183)
    hi = None
    for (h, s) in cons:
        A, B, C, D = h
        c0, cm, cp, cq, den = coeffs(A, B, C, D, rho, mode)
        a = c0 + cp * p + cq * q
        b = cm
        if s == 0:
            if b == 0:
                if a != 0:
                    return False
            else:
                m0 = F(-a, b)
                if m0.denominator != 1:
                    return False
                mi = int(m0)
                if mi < 183:
                    return False
                if mode == 'half' and ((mi - p) & 1):
                    return False
                return True
        else:
            bb = s * b
            rhs = 1 - s * a
            if bb == 0:
                if 0 < rhs:
                    return False
            elif bb > 0:
                v = F(rhs, bb)
                if v > lo:
                    lo = v
            else:
                v = F(rhs, bb)
                if hi is None or v < hi:
                    hi = v
    if hi is None:
        if mode == 'half':
            mlo = -((-lo.numerator) // lo.denominator)
            return True
        return True
    mlo = -((-lo.numerator) // lo.denominator)   # ceil(lo)
    mhi = hi.numerator // hi.denominator          # floor(hi)
    if mlo > mhi:
        return False
    if mode == 'half':
        m0 = mlo if (mlo - p) % 2 == 0 else mlo + 1
        return m0 <= mhi
    return True
