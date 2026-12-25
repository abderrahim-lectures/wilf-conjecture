#!/usr/bin/env python3
"""Closed-form universal Macaulay necessary inequalities I3, I4, I5 (m1).

All arithmetic is exact Python int.  alpha_j, p_j use the standard project
conventions: alpha=(alpha_0,...,alpha_q), p=(p_0,...,p_q), p_1=alpha_1+1.

Every function returns the exact slack (right hand side minus left hand side);
a realizable numerical semigroup in the stated depth range must have slack>=0.
All three inequalities are unconditional (no hypothesis on p_2,p_3,p_4):
  I3 for all q>=4;
  I4 for q>=5 interior alpha_4-p_4, and q=4 top level alpha_q;
  I5 for q>=6 interior alpha_5-p_5, and q=5 top level alpha_q.
The dual proofs are in REPORT.md; exhaustive/random checks in controls.py.
"""
from math import comb


def M4_capacity(A, p2, p3):
    """Sum of capacities of the eight coarse types whose window contains
    level 4, excluding the pure level-1 size-4 type (covered by M(4,1)):
    the eight summands are A p2, A C(p2+1,2), A p3, C(A+1,2)p2,
    C(A+2,3), p2 p3, C(p2+1,2), C(p2+2,3)."""
    return (A * p2 + A * p3 + comb(A + 1, 2) * p2 + p2 * p3
            + (A + 1) * comb(p2 + 1, 2) + comb(p2 + 2, 3)
            + comb(A + 2, 3))


def M5_capacity(A, p2, p3, p4):
    """Sum of capacities of the eighteen coarse types whose window contains
    level 5, excluding the pure level-1 size-5 type (covered by M(5,1))."""
    cA2 = comb(A + 1, 2)
    cA3 = comb(A + 2, 3)
    cA4 = comb(A + 3, 4)
    cp2 = comb(p2 + 1, 2)
    cp3 = comb(p2 + 2, 3)
    cp4 = comb(p2 + 3, 4)
    cp3s = comb(p3 + 1, 2)
    return (A * p2 * p3 + A * p3 + A * p4 + A * cp2 + A * cp3
            + p2 * p3 + p2 * p4 + p2 * cA2 + p2 * cA3
            + p3 * cA2 + p3 * cp2 + cA2 * cp2
            + cA3 + cA4 + cp2 + cp3 + cp4 + cp3s)


def slack_I3(A, alpha2, alpha3, p2, p3):
    """Valid for all q>=4:
    3(alpha_3-p_3) <= (A-1)alpha_2 + (2A+1)p_2
                       + 3 C(A+1,2) + 3 C(p_2+1,2).
    """
    lhs = 3 * (alpha3 - p3)
    rhs = ((A - 1) * alpha2 + (2 * A + 1) * p2
           + 3 * comb(A + 1, 2) + 3 * comb(p2 + 1, 2))
    return rhs - lhs


def slack_I4_interior(A, alpha3, alpha4, p2, p3, p4):
    """Valid for q>=5 (unconditional):
    4(alpha_4-p_4) <= (A-1)(alpha_3-p_3) + 4 M4_capacity.
    """
    lhs = 4 * (alpha4 - p4)
    rhs = (A - 1) * (alpha3 - p3) + 4 * M4_capacity(A, p2, p3)
    return rhs - lhs


def slack_I4_top4(A, alpha3, alpha_q, p2, p3):
    """Valid for q=4 (unconditional; top level equality is alpha_q):
    4 alpha_q <= (A-1)(alpha_3-p_3) + 4 M4_capacity.
    """
    lhs = 4 * alpha_q
    rhs = (A - 1) * (alpha3 - p3) + 4 * M4_capacity(A, p2, p3)
    return rhs - lhs


def slack_I5_interior(A, alpha4, alpha5, p2, p3, p4, p5):
    """Valid for q>=6 (unconditional):
    5(alpha_5-p_5) <= (A-1)(alpha_4-p_4) + 5 M5_capacity.
    """
    lhs = 5 * (alpha5 - p5)
    rhs = (A - 1) * (alpha4 - p4) + 5 * M5_capacity(A, p2, p3, p4)
    return rhs - lhs


def slack_I5_top5(A, alpha4, alpha_q, p2, p3, p4):
    """Valid for q=5 (unconditional; top level equality is alpha_q):
    5 alpha_q <= (A-1)(alpha_4-p_4) + 5 M5_capacity.
    """
    lhs = 5 * alpha_q
    rhs = (A - 1) * (alpha4 - p4) + 5 * M5_capacity(A, p2, p3, p4)
    return rhs - lhs


def slacks_for_invariants(inv):
    """Return dict name->slack for all applicable inequalities of a semigroup."""
    q = inv['q']
    a = inv['alpha']
    p = inv['p']
    out = {}
    if q >= 4:
        out['I3'] = slack_I3(a[1], a[2], a[3], p[2], p[3])
        if q == 4:
            out['I4'] = slack_I4_top4(a[1], a[3], a[q], p[2], p[3])
        else:
            out['I4'] = slack_I4_interior(a[1], a[3], a[4], p[2], p[3], p[4])
        if q == 5:
            out['I5'] = slack_I5_top5(a[1], a[4], a[q], p[2], p[3], p[4])
        elif q >= 6:
            out['I5'] = slack_I5_interior(a[1], a[4], a[5], p[2], p[3], p[4], p[5])
    return out
