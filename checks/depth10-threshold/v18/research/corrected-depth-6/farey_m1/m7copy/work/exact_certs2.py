#!/usr/bin/env python3
"""Exact rational dual extraction for auglp models via nonnegative reformulation."""
from fractions import Fraction as F
import sys, json, time
sys.path.insert(0, '.')
import auglp as au
sys.path.insert(0, '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import typewindow as tw
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

DENS = (10**2, 10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**10,
        10**12, 10**15, 10**18, 10**24)


def to_nonneg_model(model):
    oldvars = model['vars']
    yv = [v for v in oldvars if v[0] == 'y']
    xv = [v for v in oldvars if v[0] == 'X']
    groups = [v[1] for v in xv]
    nu = model['nu']
    newvars = list(yv)
    idx = {}
    for i, v in enumerate(yv):
        idx[('y', v[1], v[2])] = i
    offZ = len(newvars)
    for gi, u in enumerate(groups):
        newvars.append(('Z', u)); newvars.append(('W', u))
        idx[('Z', u)] = offZ + 2 * gi
        idx[('W', u)] = offZ + 2 * gi + 1
    offA = len(newvars)
    newvars.append(('alpha',))
    idx[('alpha',)] = offA
    N = len(newvars)

    def expr(v):
        if v[0] == 'y':
            return {idx[('y', v[1], v[2])]: F(1)}
        if v[0] == 'X':
            u = v[1]
            if u == 1:
                return {idx[('Z', 1)]: F(1)}
            d = {idx[('Z', u)]: F(1)}
            d[offA] = d.get(offA, F(0)) - F(nu[u])
            return d
        if v[0] == 'alpha':
            return {offA: F(1)}
        raise ValueError(v)

    c = [F(0)] * N
    for i, v in enumerate(oldvars):
        if v[0] == 'y':
            c[idx[('y', v[1], v[2])]] = model['c'][i]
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
    for u in groups:
        cnt = nu[u]
        if u == 1:
            d = {idx[('Z', 1)]: F(1), idx[('W', 1)]: F(1), offA: F(cnt)}
            eqs.append((d, F(cnt)))
        else:
            d = {idx[('Z', u)]: F(1), idx[('W', u)]: F(1)}
            eqs.append((d, F(cnt)))
    return dict(const=model['const'], c=c, rows=rows, eqs=eqs, N=N,
                vars=newvars, groups=groups, nu=nu, q=model['q'],
                p=model['p'], n=model['n'])


def solve_float_nonneg(nm):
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
    A_eq = csr_matrix((datae, (rie, cie)), shape=(ne, N)).tocsc() if ne else None
    c = np.array([float(x) for x in nm['c']])
    res = linprog(c, A_ub=A_ub, b_ub=ub, A_eq=A_eq, b_eq=(beq if ne else None),
                  bounds=[(0, None)] * N, method='highs')
    if not res.success:
        return None, None, None, None
    return (float(nm['const']) + res.fun,
            list(res.ineqlin.marginals),
            list(res.eqlin.marginals) if ne else [],
            list(res.x))


def verify_dual_nonneg(nm, mu_sparse, nu_sparse):
    N = nm['N']; acc = {}; dobj = F(0)
    seen = set()
    for ri, num, den in mu_sparse:
        if ri in seen:
            raise AssertionError(('dup_mu', ri))
        seen.add(ri)
        yi = F(num, den)
        if yi > 0:
            raise AssertionError(('pos_mu', ri, yi))
        d, ub = nm['rows'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    seen = set()
    for ri, num, den in nu_sparse:
        if ri in seen:
            raise AssertionError(('dup_nu', ri))
        seen.add(ri)
        yi = F(num, den)
        d, ub = nm['eqs'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    for k in range(N):
        if acc.get(k, F(0)) > nm['c'][k]:
            raise AssertionError(('infeas', k, nm['vars'][k],
                                  acc.get(k, F(0)), nm['c'][k]))
    return nm['const'] + dobj


def rationalize_sparse(vec, den, tol=1e-11):
    out = []
    for i, v in enumerate(vec):
        if abs(v) < tol:
            continue
        q = F(float(v)).limit_denominator(den)
        if q != 0:
            out.append([i, q.numerator, q.denominator])
    return out


def try_dual_nonneg(nm, marg_ineq, marg_eq):
    best = None
    for tol in (1e-12, 1e-10, 1e-8, 1e-6):
        for den in DENS:
            mu = rationalize_sparse(marg_ineq, den, tol)
            nu = rationalize_sparse(marg_eq, den, tol)
            try:
                lb = verify_dual_nonneg(nm, mu, nu)
                if best is None or lb > best[2]:
                    best = (mu, nu, lb)
                return mu, nu, lb
            except AssertionError:
                continue
    return None, None, None


def make_cert(r, cellfree=True, lam=None, mu=None, is_open=False, shadow=True,
              moment=True):
    q = r['q']; p = r['p']; H = r['H']
    m = au.build_aug(p, q, lam=lam, mu=mu, is_open=is_open,
                     cellfree=cellfree, moment=moment,
                     shadow=('coarse' if shadow else False))
    nm = to_nonneg_model(m)
    res = solve_float_nonneg(nm)
    if res[0] is None:
        raise RuntimeError('LP infeasible?')
    val, mi, me, xsol = res
    mu_s, nu_s, lb = try_dual_nonneg(nm, mi, me)
    if mu_s is None or lb <= H - 1:
        # robust affine recovery
        import dual_recover, dual_recover2
        aff = dual_recover.build_affine(nm, mi, me, xsol)
        t = dual_recover2.find_feasible(aff)
        if t is not None:
            mu2, nu2 = dual_recover.make_dual(aff, t)
            try:
                lb2 = verify_dual_nonneg(nm, mu2, nu2)
                if mu_s is None or lb2 > lb:
                    mu_s, nu_s, lb = mu2, nu2, lb2
            except AssertionError:
                pass
    if mu_s is None:
        raise RuntimeError('no exact dual found')
    rec = dict(q=q, n=r['n'], p=p, H=H, cellfree=cellfree,
               lam=None if lam is None else [lam.numerator, lam.denominator],
               mu_cell=None if mu is None else [mu.numerator, mu.denominator],
               is_open=is_open, shadow=bool(shadow), moment=bool(moment),
               lb=[lb.numerator, lb.denominator],
               dual_ineq=mu_s, dual_eq=nu_s, float_val=val)
    return rec, lb


def check_cert(rec):
    q = rec['q']; p = rec['p']
    lam = None if rec['lam'] is None else F(*rec['lam'])
    mu = None if rec['mu_cell'] is None else F(*rec['mu_cell'])
    m = au.build_aug(p, q, lam=lam, mu=mu, is_open=rec['is_open'],
                     cellfree=rec['cellfree'], moment=rec['moment'],
                     shadow=('coarse' if rec['shadow'] else False))
    nm = to_nonneg_model(m)
    lb = verify_dual_nonneg(nm, rec['dual_ineq'], rec['dual_eq'])
    assert lb == F(*rec['lb']), ('lb mismatch', lb, rec['lb'])
    return lb


if __name__ == '__main__':
    tests = [
        (7, [3, 2, 0, 0, 0, 0], -205, False),
        (8, [1, 2, 1, 0, 0, 0, 0], -116, False),
    ]
    for q, p, H, sh in tests:
        r = dict(q=q, n=sum(p), p=p, H=H)
        t0 = time.time()
        rec, lb = make_cert(r, cellfree=True, shadow=sh)
        print(q, p, 'lb', lb, '>H-1?', lb > H - 1,
              'ineq', len(rec['dual_ineq']), 'eq', len(rec['dual_eq']),
              't', round(time.time() - t0, 2))
        print('recheck', check_cert(rec))
