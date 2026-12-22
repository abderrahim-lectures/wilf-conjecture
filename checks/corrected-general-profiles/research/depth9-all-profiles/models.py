#!/usr/bin/env python3
"""Exact rational models for q=9 all-profile certificates.

Models:
  build_linear_model(p, lam, mu, is_open)
      base q=9 type/level/band relaxation + valid linear rows L1/L2/SC-h/selfCk.
  build_moment_model(p, lam, mu, is_open)
      base with binary-support (C) big-M rows + L1/L2/SC-h/selfCk + first-moment rows.
  build_refined_model(b1,b2,lam,mu,is_open)
      element-level capacity-1 refinement with sound carry/activity constraints
      (used for the single residual (p1,p2)=(2,1) cell).

All arithmetic is exact Fractions/integers; no floating point.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

Q = 9
BPS = sorted(set(F(a, b) for b in range(1, Q) for a in range(b + 1)))

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def profiles(n):
    def rec(level, rem):
        if level == Q - 2:
            yield (rem,)
            return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def cell_list():
    out = []
    for i in range(len(BPS) - 1):
        a, b = BPS[i], BPS[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def Kfun(n):
    return n * (n - 1) * (Q - 1) + comb(n + Q - 2, Q - 1) - n * n

def profile_cache(p):
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, Q - 1))
    b = {1: p[0] - 1}
    for j in range(2, Q - 1): b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    for r in range(2, Q + 1):
        for cu in combinations_with_replacement(supports, r):
            cnt = {}
            for u in cu: cnt[u] = cnt.get(u, 0) + 1
            cap = 1
            for u, k in cnt.items(): cap *= comb(b[u] + k - 1, k)
            n1 = cnt.get(1, 0); S = sum(cu); c1 = n1 - r + 1
            cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
    pfull = {j: p[j - 1] for j in range(1, Q - 1)}
    h1vals = {}
    for w in range(1, Q + 1):
        h1vals[w] = sum(pfull.get(j, 0) for j in range(1, min(w, Q - 1) + 1)) - 1
    return dict(n=n, Lp=Lp, b=b, cand=cand, h1vals=h1vals)

def base_model(p, lam, mu, is_open, with_C=False, cache=None):
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, Q - 1))
    b = {1: p[0] - 1}
    for j in range(2, Q - 1):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    types = []
    fl_lam = {c: ffloor(F(c) * lam) for c in range(-Q, Q + 1)}
    fl_mu = {c: ffloor(F(c) * mu) for c in range(-Q, Q + 1)}
    tmax_add = {r: fceil(F(r) - F(r - 1) * lam) - 1 for r in range(2, Q + 1)}
    if cache is not None:
        for (r, cntt, cap, S, c1) in cache['cand']:
            tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
            tmax = S + tmax_add[r]
            lo = r if r >= tmin else tmin
            if lo < 2: lo = 2
            hi = Q if Q <= tmax else tmax
            if lo <= hi: types.append((r, cntt, cap, S, lo, hi))
    else:
        for r in range(2, Q + 1):
            for cu in combinations_with_replacement(supports, r):
                cnt = {}
                for u in cu: cnt[u] = cnt.get(u, 0) + 1
                cap = 1
                for u, k in cnt.items(): cap *= comb(b[u] + k - 1, k)
                n1 = cnt.get(1, 0); S = sum(cu); c1 = n1 - r + 1
                tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
                tmax = S + tmax_add[r]
                lo = r if r >= tmin else tmin
                if lo < 2: lo = 2
                hi = Q if Q <= tmax else tmax
                if lo <= hi:
                    types.append((r, tuple(sorted(cnt.items())), cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1): vars_.append((ti, j))
    N = len(vars_)
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
    const = F(Kfun(n)) - n * Lp + lam * n + extra
    coeff = [F(n * (Q - j) - Q) + lam for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd: rows.append((dd, ub))
    bytype = {}
    for i, (ti, j) in enumerate(vars_): bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype: add({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_): byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, Q + 1):
        if r in byr: add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    pfull = {j: p[j - 1] for j in range(1, Q - 1)}
    def h1(w):
        if cache is not None: return cache['h1vals'][w]
        return sum(pfull.get(j, 0) for j in range(1, min(w, Q - 1) + 1)) - 1
    Hcache = {(r, w): {} for w in range(1, Q + 1) for r in range(2, Q + 1)}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(max(1, j - r + 1), Q + 1):
            Hcache[(r, w)][i] = 1
    for w in range(1, Q + 1):
        H1 = h1(w)
        for r in range(2, Q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur: add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r * v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    bv = {}
    for r in range(2, Q + 1):
        for j in range(r, Q + 1):
            bv[(r, j)] = [i for i, (ti, jj) in enumerate(vars_)
                          if types[ti][0] == r and jj == j]
    pairs = [(r, j) for r in range(2, Q + 1) for j in range(r, Q + 1) if bv[(r, j)]]
    P = len(pairs); pid = {pr: k for k, pr in enumerate(pairs)}
    if with_C:
        TOT = N + P
        cvec = coeff + [F(0)] * P
        for (r, j) in pairs:
            d = {i: 1 for i in bv[(r, j)]}
            d[N + pid[(r, j)]] = -F(comb(n + r - 2, r))
            add(d, 0)
        for k in range(P): add({N + k: 1}, 1)
        Mbig = F(sum(comb(n + r - 2, r) for r in range(2, Q + 1)) + sum(b.values()) + 10)
        strata = []
        for j in sorted(b): strata.append((j, 1, None, b[j]))
        for (r, j) in pairs: strata.append((j, r, pid[(r, j)], None))
        for ia, (u, r, pia, fixa) in enumerate(strata):
            for ib in range(ia, len(strata)):
                v, s, pib, fixb = strata[ib]
                t = r + s
                Bt = F(comb(n + t - 2, t))
                d = {}
                if t <= Q:
                    for l in range(t, min(Q, u + v - 2) + 1):
                        for i in bv.get((t, l), []): d[i] = d.get(i, 0) + 1
                if r >= 2:
                    for i in bv.get((r, u), []): d[i] = d.get(i, 0) + 1
                if s >= 2:
                    for i in bv.get((s, v), []): d[i] = d.get(i, 0) + 1
                cb = F(fixa if r == 1 else 0) + F(fixb if s == 1 else 0)
                nz = 0
                if r >= 2:
                    d[N + pia] = d.get(N + pia, 0) + Mbig; nz += 1
                if s >= 2:
                    d[N + pib] = d.get(N + pib, 0) + Mbig; nz += 1
                add(d, Bt + 1 - cb + nz * Mbig)
    else:
        TOT = N; cvec = coeff; pairs = []; P = 0
    return dict(const=const, c=cvec, rows=rows, N=N, P=P, TOT=TOT,
                vars=vars_, types=types, pairs=pairs, b=b, bv=bv,
                n=n, p=tuple(p), lam=lam, mu=mu, is_open=is_open, Lp=Lp)

def add_bv_map(model):
    bv = {}
    for i, (ti, j) in enumerate(model['vars']):
        r = model['types'][ti][0]
        bv.setdefault((r, j), []).append(i)
    return bv

def add_linear_extras(model):
    rows = []; n = model['n']; b = model['b']; bv = add_bv_map(model)
    # L1a same-stratum (C)
    for r in range(2, Q + 1):
        t = 2 * r
        for u in range(r, Q + 1):
            if not bv.get((r, u)): continue
            d = {}
            for i in bv[(r, u)]: d[i] = d.get(i, 0) + 2
            if t <= Q:
                for l in range(t, min(Q, 2 * u - 2) + 1):
                    for i in bv.get((t, l), []): d[i] = d.get(i, 0) + 1
            if d: rows.append(({k: v for k, v in d.items() if v}, comb(n + t - 2, t) + 1))
    # L1b primitive pair
    B2 = comb(n, 2)
    for u in sorted(b):
        d = {}
        for l in range(2, min(Q, 2 * u - 2) + 1):
            for i in bv.get((2, l), []): d[i] = d.get(i, 0) + 1
        if d: rows.append(({k: v for k, v in d.items() if v}, B2 + 1 - 2 * b[u]))
    # L2 fixed primitive
    for u in sorted(b):
        for s in range(1, Q):
            t = 1 + s
            if t > Q: continue
            Bt = comb(n + t - 2, t)
            if s == 1:
                for v in sorted(b):
                    d = {}
                    for l in range(t, min(Q, u + v - 2) + 1):
                        for i in bv.get((t, l), []): d[i] = d.get(i, 0) + 1
                    if d: rows.append(({k: vv for k, vv in d.items() if vv}, Bt - b[v]))
            else:
                for v in range(s, Q + 1):
                    if not bv.get((s, v)): continue
                    d = {}
                    for i in bv[(s, v)]: d[i] = d.get(i, 0) + 1
                    for l in range(t, min(Q, u + v - 2) + 1):
                        for i in bv.get((t, l), []): d[i] = d.get(i, 0) + 1
                    if d: rows.append(({k: vv for k, vv in d.items() if vv}, Bt))
    # SC-h (includes h=0 with k>=2; r=1 h>=1)
    for r in range(2, Q + 1):
        for u in range(r, Q + 1):
            if not bv.get((r, u)): continue
            for k in range(1, Q // r + 1):
                for h in range(0, Q + 1):
                    s = k * r + h
                    if s > Q: break
                    if h == 0 and k < 2: continue
                    if not any(k * u + h * jj - k - h + 1 > Q for jj in sorted(b)): continue
                    d = {}
                    for idx in bv[(r, u)]: d[idx] = d.get(idx, 0) + 1
                    for j in range(s, Q + 1):
                        for idx in bv.get((s, j), []): d[idx] = d.get(idx, 0) + 1
                    if d: rows.append(({k2: v for k2, v in d.items() if v}, comb(n + s - 2, s)))
    for u in sorted(b):
        for h in range(1, Q + 1):
            s = 1 + h
            if s > Q: break
            if not any(u + h * jj - h > Q for jj in sorted(b)): continue
            d = {}
            for j in range(s, Q + 1):
                for idx in bv.get((s, j), []): d[idx] = d.get(idx, 0) + 1
            if d: rows.append(({k2: v for k2, v in d.items() if v}, comb(n + s - 2, s) - b[u]))
    # selfCk
    for r in range(2, Q + 1):
        for u in range(r, Q + 1):
            for k in range(2, Q // r + 1):
                t = k * r
                if t > Q: break
                d = {}
                for idx in bv.get((r, u), []): d[idx] = d.get(idx, 0) + k
                for j in range(t, Q + 1):
                    if j <= k * u - k or j >= k * u + k:
                        for idx in bv.get((t, j), []): d[idx] = d.get(idx, 0) + 1
                if d: rows.append(({k2: F(v) for k2, v in d.items() if v}, F(comb(n + t - 2, t) + (k - 1))))
    for u in sorted(b):
        for k in range(2, Q + 1):
            d = {}
            for j in range(k, Q + 1):
                if j <= k * u - k or j >= k * u + k:
                    for idx in bv.get((k, j), []): d[idx] = d.get(idx, 0) + 1
            if d: rows.append(({k2: v for k2, v in d.items() if v}, comb(n + k - 2, k) - k * b[u] + (k - 1)))
    return rows

def build_linear_model(p, lam, mu, is_open, cache=None):
    m = base_model(p, lam, mu, is_open, with_C=False, cache=cache)
    m['rows'] = m['rows'] + add_linear_extras(m)
    return m

def build_moment_model(p, lam, mu, is_open):
    m = base_model(p, lam, mu, is_open, with_C=True)
    m['rows'] = m['rows'] + add_linear_extras(m)
    n = m['n']; bdict = m['b']; b1 = bdict.get(1, 0); b2 = bdict.get(2, 0)
    if any(u >= 3 for u in bdict):
        raise ValueError('moment model only for support {1,2}')
    Nx = m['N']; P = m['P']; btot = m['TOT']; nz = btot - Nx
    alpha_col = btot; Y1c = btot + 1; Y2c = btot + 2; cur = btot + 3
    types = []
    for r in range(2, 10):
        for n1 in range(r + 1):
            n2 = r - n1
            if n1 > 0 and b1 == 0: continue
            if n2 > 0 and b2 == 0: continue
            cap = 1
            if n1 > 0: cap *= comb(b1 + n1 - 1, n1)
            if n2 > 0: cap *= comb(b2 + n2 - 1, n2)
            if cap == 0: continue
            S = n1 + 2 * n2
            jlo = max(1, S - (r - 1)); jhi = S + r - 1
            types.append(dict(r=r, n1=n1, n2=n2, cap=cap, S=S, jlo=jlo, jhi=jhi))
    umap = {}
    for ti, T in enumerate(types):
        for j in range(T['jlo'], T['jhi'] + 1):
            umap[(ti, j)] = cur; cur += 1
    Ntot = cur
    c = [F(0)] * Ntot
    for i in range(btot): c[i] = m['c'][i]
    rows = []
    def add(d, ub):
        dd = {kk: F(v) for kk, v in d.items() if v != 0}
        if dd: rows.append((dd, F(ub)))
    for d, ub in m['rows']: add(dict(d), ub)
    add({alpha_col: -1}, -lam); add({alpha_col: 1}, mu)
    add({Y1c: -1}, 0); add({Y1c: 1}, b1)
    add({Y2c: -1}, 0); add({Y2c: 1}, b2)
    for zi in range(nz): add({Nx + zi: 1}, 1)
    xtype = {}
    for vi, (ti, j) in enumerate(m['vars']):
        T = m['types'][ti]; r = T[0]; cnt = dict(T[1]); n1 = cnt.get(1, 0)
        xtype.setdefault((r, n1), []).append((j, vi))
    for ti, T in enumerate(types):
        r = T['r']; n1 = T['n1']; n2 = T['n2']; cap = T['cap']; S = T['S']
        xlist = xtype.get((r, n1), [])
        us = {j: umap[(ti, j)] for j in range(T['jlo'], T['jhi'] + 1)}
        add({u: 1 for u in us.values()}, cap)
        add({u: -1 for u in us.values()}, -cap)
        for j, vi in xlist:
            if j not in us: add({vi: 1}, 0)
            else: add({vi: 1, us[j]: -1}, 0)
        d = {u: j for j, u in us.items()}
        d[alpha_col] = d.get(alpha_col, 0) + cap * (r - 1)
        if b1 > 0 and n1 > 0: d[Y1c] = d.get(Y1c, 0) - F(cap * n1, b1)
        if b2 > 0 and n2 > 0: d[Y2c] = d.get(Y2c, 0) - F(cap * n2, b2)
        add(d, cap * S)
        d = {u: -j for j, u in us.items()}
        d[alpha_col] = d.get(alpha_col, 0) - cap * (r - 1)
        if b1 > 0 and n1 > 0: d[Y1c] = d.get(Y1c, 0) + F(cap * n1, b1)
        if b2 > 0 and n2 > 0: d[Y2c] = d.get(Y2c, 0) + F(cap * n2, b2)
        add(d, -cap * S + cap)
    return dict(const=m['const'], c=c, rows=rows, N=Ntot, base=m, nz=nz)

# refined element-level model with sound carry (uses refined_model.py + carry_sound.py)
def build_refined_model(b1, b2, lam, mu, is_open):
    from refined_model import build_refined_12
    from carry_sound import add_carry_sound
    m = build_refined_12(b1, b2, lam, mu, is_open, with_order=True)
    mm = add_carry_sound(m, b1, b2)
    mm['n_x'] = m['N']
    mm['free'] = set(range(m['N'], mm['N']))
    return mm


# activity + moment model for support {1,2} residual cells
def build_activity_model(b1, b2, lam, mu, is_open):
    from refined_model import build_refined_12
    from carry_activity import add_carry_activity
    from add_activity_moment import add_moment_to_activity
    m = build_refined_12(b1, b2, lam, mu, is_open, with_order=False)
    cc = add_carry_activity(m, b1, b2)
    mr = add_moment_to_activity(cc, m, b1, b2)
    cc['rows'] = cc['rows'] + mr
    xN = m['N']; k = b1 + b2
    # columns: x 0..xN-1; alpha xN; y xN+1..xN+k; then pairs u,w starting xN+1+k
    ucols = set(range(xN + 1 + k, cc['N'], 2))
    free = set(range(cc['N'])) - ucols - set(range(xN))
    cc['n_x'] = xN
    cc['u_cols'] = ucols
    cc['free'] = free
    return cc

def verify_dual(model, y_sparse, target=F(-1)):
    """Exact dual check: y_i <= 0, A^T y <= c (all vars >=0), lb > target."""
    N = model['N']; M = len(model['rows'])
    acc = {}
    dobj = F(0)
    seen = set()
    for item in y_sparse:
        ri, num, den = item
        if ri in seen: raise AssertionError(('duplicate row', ri))
        seen.add(ri)
        yi = F(num, den) if isinstance(num, int) else F(num)
        if yi > 0: raise AssertionError(('positive dual', ri, yi))
        d, ub = model['rows'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * a
    free = model.get('free', ())
    for k in range(N):
        val = acc.get(k, F(0))
        if k in free:
            if val != model['c'][k]:
                raise AssertionError(('dual free equality', k, val, model['c'][k]))
        else:
            if val > model['c'][k]:
                raise AssertionError(('dual infeasible', k, val, model['c'][k]))
    lb = model['const'] + dobj
    if lb <= target:
        raise AssertionError(('bound <= target', lb, target))
    return lb
