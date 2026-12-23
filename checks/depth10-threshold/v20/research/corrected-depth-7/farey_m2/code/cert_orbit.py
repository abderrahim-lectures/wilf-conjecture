#!/usr/bin/env python3
"""Exact dual certificate generation and verification for orbit-int models."""
from fractions import Fraction as F
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import orbit_int as oi
import exact_certs2 as ec
import exact_indz as ei
import dual_recover2 as dr2

def make_orbit_cert(r, lam, mu, is_open, H):
    q, n, p = r['q'], r['n'], r['p']
    m = oi.build_orbit(p, q, lam=lam, mu=mu, cellfree=False)
    nm = oi.to_nonneg(m)
    val, x, mi, me = oi.solve_float_nm(nm)
    if val is None:
        raise RuntimeError('LP infeasible')
    m1, n1, lb = ec.try_dual_nonneg(nm, mi, me)
    if m1 is None or lb <= H - 1:
        aff = ei._build_affine_general(nm, mi, me, x)
        t = dr2.find_feasible(aff)
        if t is not None:
            m2, n2 = ei._make_dual_general(aff, t)
            try:
                lb2 = ei.verify_dual_nm(nm, m2, n2)
                if m1 is None or lb2 > lb:
                    m1, n1, lb = m2, n2, lb2
            except AssertionError:
                pass
    if m1 is None:
        raise RuntimeError('no exact dual found')
    rec = dict(q=q, n=n, p=p, H=H, lam=[lam.numerator, lam.denominator],
               mu_cell=[mu.numerator, mu.denominator], is_open=bool(is_open),
               lb=[lb.numerator, lb.denominator],
               dual_ineq=m1, dual_eq=n1, float_val=val)
    return rec, lb

def check_orbit_cert(rec):
    q, p = rec['q'], rec['p']
    lam = F(*rec['lam']); mu = F(*rec['mu_cell'])
    m = oi.build_orbit(p, q, lam=lam, mu=mu, cellfree=False)
    nm = oi.to_nonneg(m)
    lb = oi.verify_dual_nm(nm, rec['dual_ineq'], rec['dual_eq'])
    assert lb == F(*rec['lb']), ('lb mismatch', lb, rec['lb'])
    return lb
