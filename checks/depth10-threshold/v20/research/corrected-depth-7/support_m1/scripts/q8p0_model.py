#!/usr/bin/env python3
"""Exact model for the q=8, n=3, support-{1,2} profile (3,0^6)
bad-strata exclusion.  All arithmetic exact int/Fraction.
Adapted from research/corrected-depth-6/support_m6_q9/scripts/q9p2_model.py
with the same audited cad_support_exact.py semantics."""
from fractions import Fraction as F
from math import gcd
import os, sys, json
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import cad_support_exact as CAD

Q = 8
TMAX = F(1, 11)
M0 = 267   # m >= M0 handled by CAD; finite enumeration covers m <= M0-1

def make_hyp():
    setup, run_profile, cells_fn = CAD.make_cad(Q, TMAX)
    S = setup(0)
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
        if s > 0 and v < 0: return False
        if s < 0 and v > 0: return False
        if s == 0 and v != 0: return False
    return True

def pinch_mode(rec, cons):
    """alpha=0 footprint of every bad stratum for this profile is (1/2,1/2)."""
    if in_closure((F(0), F(1, 2), F(1, 2)), cons):
        return 'half'
    if in_closure((F(0), F(0), F(0)), cons):
        return 'zero'
    return 'other'

def coeffs(A, B, C, D, rho, mode):
    """Integer tuple (c0, cm, cp, cq, den) with
       A*alpha + B*x + C*y - D = (c0 + cm*m + cp*p + cq*q)/(den*m)
       after alpha=rho/m, x=u/m, y=v/m and
       mode 'zero': (p,q)=(u,v);
       mode 'half': (p,q)=(2u-m, 2v-m), u=(m+p)/2, v=(m+q)/2.
       Returns (c0, cm, cp, cq, den) meaning numerator / (den*m)."""
    if mode == 'zero':
        return (A * rho, -D, B, C, 1)
    elif mode == 'half':
        return (2 * A * rho, B + C - 2 * D, B, C, 2)
    raise ValueError(mode)

def dual_rows(cons, rho, mode):
    """rows[i]=(rm,rp,rq), bs[i] such that every closure point z=(m,p,q)
       with m>=M0 satisfies rows[i].z <= bs[i].
       sign s*(c0+cm*m+cp*p+cq*q) >= 1 for s!=0; equality for s==0;
       last row encodes m >= M0: (-1,0,0).z <= -M0."""
    rows = []; bs = []
    for (h, s) in cons:
        A, B, C, D = h
        c0, cm, cp, cq, den = coeffs(A, B, C, D, rho, mode)
        if s == 0:
            rows.append((cm, cp, cq)); bs.append(-c0)
            rows.append((-cm, -cp, -cq)); bs.append(c0)
        else:
            rows.append((-s * cm, -s * cp, -s * cq)); bs.append(s * c0 - 1)
    rows.append((-1, 0, 0)); bs.append(-M0)
    return rows, bs

def strict_m_feasible(cons, rho, mode, p, q):
    """Does there exist integer m >= M0 satisfying all strict/equality
       constraints of the relatively open stratum with given (p,q)?"""
    if mode == 'half' and ((p - q) & 1):
        return False
    lo = F(M0); hi = None
    for (h, s) in cons:
        A, B, C, D = h
        c0, cm, cp, cq, den = coeffs(A, B, C, D, rho, mode)
        a = c0 + cp * p + cq * q
        b = cm
        if s == 0:
            if b == 0:
                if a != 0: return False
            else:
                m0 = F(-a, b)
                if m0.denominator != 1: return False
                mi = int(m0)
                if mi < M0: return False
                if mode == 'half' and ((mi - p) & 1): return False
                return True
        else:
            bb = s * b
            rhs = 1 - s * a
            if bb == 0:
                if 0 < rhs: return False
            elif bb > 0:
                v = F(rhs, bb)
                if v > lo: lo = v
            else:
                v = F(rhs, bb)
                if hi is None or v < hi: hi = v
    if hi is None: return True
    mlo = -((-lo.numerator) // lo.denominator)
    mhi = hi.numerator // hi.denominator
    if mlo > mhi: return False
    if mode == 'half':
        m0 = mlo if (mlo - p) % 2 == 0 else mlo + 1
        return m0 <= mhi
    return True
