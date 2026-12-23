#!/usr/bin/env python3
"""Test an augmented type-window LP with shared-offset moment cuts.

Variables:
  y[tau,j] >= 0          (active Apery counts by multiset signature tau, level j)
  X[u]                    (sum of offsets x_i over generators at level u)
  alpha                   (rho/m)
Constraints:
  standard typewindow model rows (type caps, degree caps, Macaulay bands)
  window box for (alpha, X[u]) from the cell [lam,mu]
  moment upper bound: sum_j j*y[tau,j] <= cap_tau*(S_tau + alpha + sum_u k_u/n_u X[u])
  optional threshold layer-cake cuts.
All float LP is oracle only; later exact Fraction duals are checked.
"""
from fractions import Fraction as F
from math import comb
import sys, json, time
sys.path.insert(0, '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import typewindow as tw
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def build_aug(p, q, lam=None, mu=None, is_open=False, cellfree=False,
              moment=True, threshold=False, sizecuts=False, shadow=False):
    """Return dict with const, c, rows, N, var names, etc. Rows are <=."""
    cache = tw.profile_cache(p, q)
    n = cache['n']; Lp = cache['Lp']
    nu = {}
    for u in range(1, q):
        cnt = (p[u-1] - 1) if u == 1 else p[u-1]
        if cnt > 0:
            nu[u] = cnt
    groups = sorted(nu)
    types = []
    for (r, cntt, cap, S, c1) in cache['cand']:
        if cellfree:
            tmin = S + min(0, c1)
            tmax = S + r - 1
        else:
            if c1 >= 0:
                tmin = S + tw.ffloor(F(c1) * lam)
            else:
                tmin = S + tw.ffloor(F(c1) * mu)
            tmax = S + tw.fceil(F(r) - F(r - 1) * lam) - 1
        lo = max(r, tmin, 2); hi = min(q, tmax)
        if lo <= hi:
            kd = dict(cntt)
            types.append(dict(r=r, cntt=cntt, cap=cap, S=S, lo=lo, hi=hi,
                              tmax=tmax, kd=kd))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T['lo'], T['hi'] + 1):
            vars_.append(('y', ti, j))
    offX = len(vars_)
    for u in groups:
        vars_.append(('X', u))
    offA = len(vars_)
    vars_.append(('alpha',))
    N = len(vars_)
    const = F(n * (n - 1) * (q - 1) - n * Lp)
    coeff = [F(0)] * N
    for i, v in enumerate(vars_):
        if v[0] == 'y':
            _, ti, j = v
            coeff[i] = F(n * (q - j) - q)
    rows = []

    def add(d, ub):
        dd = {i: F(x) for i, x in d.items() if x != 0}
        if dd:
            rows.append((dd, F(ub)))

    bytype = {}
    varidx = {}
    for i, v in enumerate(vars_):
        if v[0] == 'y':
            bytype.setdefault(v[1], []).append(i)
            varidx[(v[1], v[2])] = i
    for ti, T in enumerate(types):
        if ti in bytype:
            add({i: 1 for i in bytype[ti]}, T['cap'])
    byr = {}
    for i, v in enumerate(vars_):
        if v[0] == 'y':
            byr.setdefault(types[v[1]]['r'], []).append(i)
    for r in range(2, q + 1):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    pfull = {j: p[j-1] for j in range(1, q)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q-1) + 1)) - 1
    Hcache = {(r, w): {} for w in range(1, q + 1) for r in range(2, q + 1)}
    for i, v in enumerate(vars_):
        if v[0] == 'y':
            r = types[v[1]]['r']; j = v[2]
            for w in range(max(1, j - r + 1), q + 1):
                Hcache[(r, w)][i] = 1
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r * v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    ia = offA
    muA = mu if not cellfree else F(1)
    lamA = lam if not cellfree else F(0)
    add({ia: 1}, muA)
    add({ia: -1}, -lamA)
    for gi, u in enumerate(groups):
        iX = offX + gi
        cnt = nu[u]
        add({iX: 1, ia: cnt}, cnt)
        if u == 1:
            add({iX: -1}, 0)
        else:
            add({iX: -1, ia: -cnt}, 0)
    if moment:
        for ti, T in enumerate(types):
            if ti not in bytype:
                continue
            cap = F(T['cap']); S = T['S']; lo = T['lo']; tmax = T['tmax']
            base = {ia: F(1)}
            for gi, u in enumerate(groups):
                k = T['kd'].get(u, 0)
                if k:
                    base[offX + gi] = base.get(offX + gi, F(0)) + F(k, nu[u])
            d = {}
            for i in bytype[ti]:
                j = vars_[i][2]
                d[i] = F(j - lo)
            for k, v in base.items():
                d[k] = d.get(k, F(0)) - cap * v
            add(d, cap * (S - lo))
            d = {}
            for i in bytype[ti]:
                j = vars_[i][2]
                d[i] = F(tmax - j)
            for k, v in base.items():
                d[k] = d.get(k, F(0)) + cap * v
            add(d, cap * (tmax - S + 1))
    if sizecuts:
        Ngen = n - 1
        lmax = max(groups) if groups else 1
        for r in range(2, q + 1):
            # all multisets of size r have active vars maybe none; still add
            idxs = [i for i, v in enumerate(vars_)
                    if v[0] == 'y' and types[v[1]]['r'] == r]
            Br = F(comb(n + r - 2, r))
            # X_all = sum X_u
            xall = {}
            for gi, u in enumerate(groups):
                xall[offX + gi] = F(1)
            # C1_r: sum (j-r) y <= Br*( r*Lp/N + r*Xall/N + alpha )
            d = {i: F(vars_[i][2] - r) for i in idxs}
            for k, v in xall.items():
                d[k] = d.get(k, F(0)) - Br * F(r, Ngen) * v
            d[ia] = d.get(ia, F(0)) - Br
            add(d, Br * F(r * Lp, Ngen))
            # C2_r: U_r = r*lmax + ceil(r-(r-1)*lam) - 1
            if cellfree:
                Ur = r * lmax + r - 1
            else:
                Ur = r * lmax + tw.fceil(F(r) - F(r - 1) * lam) - 1
            d = {i: F(Ur - vars_[i][2]) for i in idxs}
            for k, v in xall.items():
                d[k] = d.get(k, F(0)) + Br * F(r, Ngen) * v
            d[ia] = d.get(ia, F(0)) + Br
            add(d, Br * (Ur - F(r) - F(r * Lp, Ngen) + 1))
    if shadow:
        typeidx = {}
        bysize = {}
        for ti, T in enumerate(types):
            typeidx[tuple(sorted(T['kd'].items()))] = ti
            bysize.setdefault(T['r'], []).append(ti)
        for ti, T in enumerate(types):
            if T['r'] < 3:
                continue
            if ti not in bytype:
                continue
            for u, ku in sorted(T['kd'].items()):
                if ku <= 0:
                    continue
                if shadow == 'fine':
                    sig2 = dict(T['kd'])
                    if ku == 1:
                        del sig2[u]
                    else:
                        sig2[u] = ku - 1
                    ti2 = typeidx.get(tuple(sorted(sig2.items())))
                    tis = [ti2] if ti2 is not None else []
                else:
                    tis = bysize.get(T['r'] - 1, [])
                n_u = nu[u]
                for i in bytype[ti]:
                    j = vars_[i][2]
                    if u == 1:
                        jps = [j - 1, j - 2]
                    else:
                        jps = [j - u - 1, j - u, j - u + 1]
                    d = {i: F(1)}
                    for ti2 in tis:
                        for jp in jps:
                            key = (ti2, jp)
                            if key in varidx:
                                d[varidx[key]] = d.get(varidx[key], F(0)) - F(n_u)
                    add(d, 0)
    if threshold:
        for ti, T in enumerate(types):
            if ti not in bytype:
                continue
            cap = F(T['cap']); S = T['S']; lo = T['lo']; tmax = T['tmax']
            base = {ia: cap}
            for gi, u in enumerate(groups):
                k = T['kd'].get(u, 0)
                if k:
                    base[offX + gi] = base.get(offX + gi, F(0)) + F(cap * k, nu[u])
            # A_up = cap*(S + alpha + sum ...) = cap*S + sum base*v
            # N_{>=J} <= (A_up - cap*lo)/(J-lo)
            for J in range(lo + 1, T['hi'] + 1):
                d = {i: F(J - lo) for i in bytype[ti] if vars_[i][2] >= J}
                for k, v in base.items():
                    d[k] = d.get(k, F(0)) - v
                add(d, cap * (S - lo))
    return dict(const=const, c=coeff, rows=rows, N=N, vars=vars_,
                types=types, groups=groups, nu=nu, n=n, q=q, p=tuple(p))


def solve_float(model):
    N = model['N']; rows = model['rows']; nr = len(rows)
    if N == 0:
        return float(model['const']), []
    data = []; ri = []; ci = []; ub = np.zeros(nr)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(nr, N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    # bounds: y >= 0; X free; alpha >= 0
    bnds = []
    for v in model['vars']:
        if v[0] == 'y' or v[0] == 'alpha':
            bnds.append((0, None))
        else:
            bnds.append((None, None))
    res = linprog(c, A_ub=A, b_ub=ub, bounds=bnds, method='highs')
    if not res.success:
        return None, None
    return float(model['const']) + res.fun, res.ineqlin.marginals


if __name__ == '__main__':
    tests = [
        (12, [1, 4] + [0]*9),
        (12, [2, 3] + [0]*9),
        (12, [1, 3, 1] + [0]*8),
        (9, [1, 6] + [0]*6),
        (8, [1, 2, 1] + [0]*4),
    ]
    for q, p in tests:
        for kw in [dict(moment=False), dict(moment=True), dict(moment=True, threshold=True)]:
            m = build_aug(p, q, cellfree=True, **kw)
            val, _ = solve_float(m)
            print(q, p, kw, 'N=', m['N'], 'val=', val)
