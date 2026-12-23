#!/usr/bin/env python3
"""Exact dual extraction/verification for indz_lp models (nonnegative reformulation)."""
from fractions import Fraction as F
import sys, json, time
sys.path.insert(0, '.')
import indz_lp as iz
import auglp as au
import exact_certs2 as ec
import dual_recover2 as dr2
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import sympy as sp


def to_nonneg_indz(model):
    oldvars = model['vars']; Ngen = len(model['lev'])
    # new vars: z, b (same), then for each generator Z_i,W_i, then alpha
    zvars = [v for v in oldvars if v[0] in ('z', 'b')]
    newvars = list(zvars)
    idx = {}
    for i, v in enumerate(zvars):
        idx[v] = i
    offZ = len(newvars)
    for i in range(Ngen):
        newvars.append(('Z', i)); newvars.append(('W', i))
        idx[('Z', i)] = offZ + 2*i; idx[('W', i)] = offZ + 2*i + 1
    offA = len(newvars)
    newvars.append(('alpha',)); idx[('alpha',)] = offA
    N = len(newvars)

    def expr(v):
        if v[0] in ('z', 'b'):
            return {idx[v]: F(1)}
        if v[0] == 'x':
            i = v[1]; u = model['lev'][i]
            if u == 1:
                return {idx[('Z', i)]: F(1)}
            d = {idx[('Z', i)]: F(1), offA: F(-1)}
            return d
        if v[0] == 'alpha':
            return {offA: F(1)}
        raise ValueError(v)

    c = [F(0)] * N
    for i, v in enumerate(oldvars):
        if v[0] == 'b':
            c[idx[v]] = model['c'][i]
    rows = []
    for d, ub in model['rows']:
        nd = {}
        for k, val in d.items():
            for nk, mult in expr(oldvars[k]).items():
                nd[nk] = nd.get(nk, F(0)) + val * mult
        nd = {k: v for k, v in nd.items() if v != 0}
        if nd:
            rows.append((nd, F(ub)))
    eqs = []
    for i, u in enumerate(model['lev']):
        if u == 1:
            # Z+W+alpha=1
            eqs.append(({idx[('Z', i)]: F(1), idx[('W', i)]: F(1), offA: F(1)}, F(1)))
        else:
            eqs.append(({idx[('Z', i)]: F(1), idx[('W', i)]: F(1)}, F(1)))
    return dict(const=model['const'], c=c, rows=rows, eqs=eqs, N=N,
                vars=newvars, q=model['q'], p=model['p'], n=model['n'])


def solve_float_nm(nm):
    N = nm['N']; rows = nm['rows']; eqs = nm['eqs']
    nr = len(rows); ne = len(eqs)
    data = []; ri = []; ci = []; ub = np.zeros(nr)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A_ub = csr_matrix((data, (ri, ci)), shape=(nr, N)).tocsc()
    datae = []; rie = []; cie = []; beq = np.zeros(ne)
    for i, (d, u) in enumerate(eqs):
        for k, v in d.items():
            rie.append(i); cie.append(k); datae.append(float(v))
        beq[i] = float(u)
    A_eq = csr_matrix((datae, (rie, cie)), shape=(ne, N)).tocsc()
    c = np.array([float(x) for x in nm['c']])
    res = linprog(c, A_ub=A_ub, b_ub=ub, A_eq=A_eq, b_eq=beq,
                  bounds=[(0, None)] * N, method='highs')
    if not res.success:
        return None, None, None, None
    return (float(nm['const']) + res.fun,
            list(res.ineqlin.marginals), list(res.eqlin.marginals),
            list(res.x))


def verify_dual_nm(nm, mu_sparse, nu_sparse):
    N = nm['N']; acc = {}; dobj = F(0)
    seen = set()
    for ri, num, den in mu_sparse:
        if ri in seen: raise AssertionError(('dup_mu', ri))
        seen.add(ri); yi = F(num, den)
        if yi > 0: raise AssertionError(('pos_mu', ri, yi))
        d, ub = nm['rows'][ri]; dobj += yi * F(ub)
        for k, a in d.items(): acc[k] = acc.get(k, F(0)) + yi * F(a)
    seen = set()
    for ri, num, den in nu_sparse:
        if ri in seen: raise AssertionError(('dup_nu', ri))
        seen.add(ri); yi = F(num, den)
        d, ub = nm['eqs'][ri]; dobj += yi * F(ub)
        for k, a in d.items(): acc[k] = acc.get(k, F(0)) + yi * F(a)
    for k in range(N):
        if acc.get(k, F(0)) > nm['c'][k]:
            raise AssertionError(('infeas', k, nm['vars'][k],
                                  acc.get(k, F(0)), nm['c'][k]))
    return nm['const'] + dobj


def _build_affine_general(nm, mi, me, xsol, tol_mu=1e-9, tol_pos=1e-8):
    nr = len(nm['rows']); ne = len(nm['eqs']); N = nm['N']
    sel_mu = [i for i, v in enumerate(mi) if abs(v) > tol_mu]
    sel_nu = [j for j, v in enumerate(me) if abs(v) > tol_mu]
    pos = [k for k in range(N) if xsol[k] > tol_pos]
    unknowns = [('mu', i) for i in sel_mu] + [('nu', j) for j in sel_nu]
    U = len(unknowns); uidx = {u: t for t, u in enumerate(unknowns)}
    M = []; rhs = []
    for k in pos:
        row = [sp.Rational(0)] * U
        for i in sel_mu:
            d, ub = nm['rows'][i]
            if k in d:
                v = d[k]; row[uidx[('mu', i)]] = sp.Rational(v.numerator, v.denominator)
        for j in sel_nu:
            d, ub = nm['eqs'][j]
            if k in d:
                v = d[k]; row[uidx[('nu', j)]] = sp.Rational(v.numerator, v.denominator)
        M.append(row); rhs.append(sp.Rational(nm['c'][k].numerator, nm['c'][k].denominator))
    if U == 0:
        return dict(sel_mu=[], sel_nu=[], unknowns=[], part=[], V=[], d=0,
                    ineq=[], ineq_names=[])
    aug = sp.Matrix(M).row_join(sp.Matrix(rhs))
    rref, piv = aug.rref()
    if U in piv:
        raise RuntimeError('affine system inconsistent')
    free = [j for j in range(U) if j not in piv]
    part = [F(0)] * U
    for ri, pcol in enumerate(piv):
        part[pcol] = F(int(rref[ri, U].p), int(rref[ri, U].q))
    V = []
    for fj in free:
        vec = [F(0)] * U; vec[fj] = F(1)
        for ri, pcol in enumerate(piv):
            val = -rref[ri, fj]; vec[pcol] = F(int(val.p), int(val.q))
        V.append(vec)
    d = len(free)
    ineq = []; ineq_names = []

    def ex(k):
        acc = [F(0)] * (d + 1)
        for ii, i in enumerate(sel_mu):
            dsrc, ub = nm['rows'][i]
            if k in dsrc:
                a = F(dsrc[k]); acc[0] += a * part[ii]
                for jj in range(d): acc[jj+1] += a * V[jj][ii]
        for jj2, j in enumerate(sel_nu):
            dsrc, ub = nm['eqs'][j]
            if k in dsrc:
                a = F(dsrc[k]); idx = len(sel_mu) + jj2
                acc[0] += a * part[idx]
                for jj in range(d): acc[jj+1] += a * V[jj][idx]
        return acc
    for k in range(N):
        acc = ex(k)
        b = nm['c'][k] - acc[0]
        coeff = [acc[jj+1] for jj in range(d)]
        ineq.append((coeff, b)); ineq_names.append(('var', k))
    # mu_i <= 0
    for ii, i in enumerate(sel_mu):
        b = -part[ii]
        coeff = [V[jj][ii] for jj in range(d)]
        ineq.append((coeff, b)); ineq_names.append(('mu', i))
    return dict(sel_mu=sel_mu, sel_nu=sel_nu, unknowns=unknowns, part=part,
                V=V, d=d, ineq=ineq, ineq_names=ineq_names)


def _make_dual_general(aff, t):
    d = aff['d']; sol = aff['part'][:]
    for j in range(d):
        for tt in range(len(sol)):
            sol[tt] += aff['V'][j][tt] * t[j]
    mu = [[i, int(sol[aff['unknowns'].index(('mu', i))].numerator),
           int(sol[aff['unknowns'].index(('mu', i))].denominator)]
          for i in aff['sel_mu'] if sol[aff['unknowns'].index(('mu', i))] != 0]
    nu = [[j, int(sol[aff['unknowns'].index(('nu', j))].numerator),
           int(sol[aff['unknowns'].index(('nu', j))].denominator)]
          for j in aff['sel_nu'] if sol[aff['unknowns'].index(('nu', j))] != 0]
    return mu, nu


def try_simple_rational(nm, mi, me):
    for tol in (1e-12, 1e-10, 1e-8, 1e-6):
        for den in ec.DENS:
            mu = ec.rationalize_sparse(mi, den, tol)
            nu = ec.rationalize_sparse(me, den, tol)
            try:
                lb = verify_dual_nm(nm, mu, nu)
                return mu, nu, lb
            except AssertionError:
                continue
    return None, None, None


def make_cert_indz(r, cellfree=True, lam=None, mu=None, is_open=False):
    q = r['q']; p = r['p']; H = r['H']
    m = iz.build_indz(p, q, lam=lam, mu=mu, cellfree=cellfree)
    nm = to_nonneg_indz(m)
    val, mi, me, xsol = solve_float_nm(nm)
    if val is None:
        raise RuntimeError('infeasible?')
    m1, n1, lb = try_simple_rational(nm, mi, me)
    if m1 is None or lb <= H - 1:
        aff = _build_affine_general(nm, mi, me, xsol)
        t = dr2.find_feasible(aff)
        if t is not None:
            m2, n2 = _make_dual_general(aff, t)
            try:
                lb2 = verify_dual_nm(nm, m2, n2)
                if m1 is None or lb2 > lb:
                    m1, n1, lb = m2, n2, lb2
            except AssertionError:
                pass
    if m1 is None:
        raise RuntimeError('no exact dual')
    rec = dict(q=q, n=r['n'], p=p, H=H, model='indz', cellfree=cellfree,
               lam=None if lam is None else [lam.numerator, lam.denominator],
               mu_cell=None if mu is None else [mu.numerator, mu.denominator],
               is_open=is_open, lb=[lb.numerator, lb.denominator],
               dual_ineq=m1, dual_eq=n1, float_val=val)
    return rec, lb


def check_cert_indz(rec):
    q = rec['q']; p = rec['p']
    lam = None if rec['lam'] is None else F(*rec['lam'])
    mu = None if rec['mu_cell'] is None else F(*rec['mu_cell'])
    m = iz.build_indz(p, q, lam=lam, mu=mu, cellfree=rec['cellfree'])
    nm = to_nonneg_indz(m)
    lb = verify_dual_nm(nm, rec['dual_ineq'], rec['dual_eq'])
    assert lb == F(*rec['lb'])
    return lb


if __name__ == '__main__':
    for q, p, H in [(7, [2, 2, 0, 0, 0, 0], -80),
                    (8, [3, 1, 0, 0, 0, 0, 0], -116)]:
        r = dict(q=q, n=sum(p), p=p, H=H)
        t0 = time.time()
        rec, lb = make_cert_indz(r, cellfree=(q == 7))
        print(q, p[:4], 'lb', lb, '>H-1', lb > H - 1, 'neq', len(rec['dual_ineq']),
              'eq', len(rec['dual_eq']), 't', round(time.time()-t0, 2))
        print('recheck', check_cert_indz(rec))
