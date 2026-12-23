#!/usr/bin/env python3
"""Standalone exact model builders for the Farey-exception certificates.

Pure Python int / fractions.Fraction; no floating point and no scipy/numpy.
The row order reproduces the certificate format of the corrected-depth-6
Farey packages so the stored dual row indices can be checked exactly.
"""
from fractions import Fraction as F
from math import comb

def bps(q):
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))

def cells(q):
    B = bps(q)
    out = []
    for i in range(len(B) - 1):
        a, b = B[i], B[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def floor_frac(x):
    return x.numerator // x.denominator

def ceil_frac(x):
    return -((-x.numerator) // x.denominator)

def h_cell(q, n):
    a, b, c, d = 0, 1, 1, q
    fs = [(a, b)]
    while c <= q:
        k = (q + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
        fs.append((a, b))
    best = None
    for i in range(len(fs) - 1):
        a1, b1 = fs[i]
        a2, b2 = fs[i + 1]
        P = a1 * b2 + a2 * b1
        Q = 2 * b1 * b2
        obj = n * (n - 1) * (q - 2)
        for r in range(2, q + 1):
            j = 1 + ((P + Q) * r) // Q
            if j <= q:
                obj += (n * (q - j) - q) * comb(n + r - 2, r)
        if best is None or obj < best:
            best = obj
    return best

def profile_cache(p, q):
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
    b = {1: p[0] - 1}
    for j in range(2, q):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    for r in range(2, q + 1):
        Smax = q + r - 1
        def rec(idx, rem, S, cnt):
            if rem == 0:
                c1 = cnt.get(1, 0) + 1 - r
                cap = 1
                for u, k in cnt.items():
                    cap *= comb(b[u] + k - 1, k)
                cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(supports):
                return
            if S + rem * supports[idx] > Smax:
                return
            u = supports[idx]
            nxt = supports[idx + 1] if idx + 1 < len(supports) else 1
            for k in range(rem + 1):
                if k > 0:
                    cnt[u] = cnt.get(u, 0) + k
                S2 = S + u * k
                if S2 + (rem - k) * nxt <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    if cnt[u] == k:
                        del cnt[u]
                    else:
                        cnt[u] -= k
        rec(0, r, 0, {})
    return dict(n=n, Lp=Lp, b=b, cand=cand, q=q, p=tuple(p))

def build_aug_raw(p, q, lam=None, mu=None, cellfree=False,
                  moment=True, shadow=False):
    cache = profile_cache(p, q)
    n = cache['n']; Lp = cache['Lp']
    nu = {}
    for u in range(1, q):
        cnt = (p[u - 1] - 1) if u == 1 else p[u - 1]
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
                tmin = S + floor_frac(F(c1) * lam)
            else:
                tmin = S + floor_frac(F(c1) * mu)
            tmax = S + ceil_frac(F(r) - F(r - 1) * lam) - 1
        lo = max(r, tmin, 2); hi = min(q, tmax)
        if lo <= hi:
            types.append(dict(r=r, cntt=cntt, cap=cap, S=S, lo=lo, hi=hi,
                              tmax=tmax, kd=dict(cntt)))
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
            coeff[i] = F(n * (q - v[2]) - q)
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
    pfull = {j: p[j - 1] for j in range(1, q)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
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
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r * v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1 + r - 1) * v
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
    if shadow:
        bysize = {}
        for ti, T in enumerate(types):
            bysize.setdefault(T['r'], []).append(ti)
        for ti, T in enumerate(types):
            if T['r'] < 3:
                continue
            if ti not in bytype:
                continue
            for u, ku in sorted(T['kd'].items()):
                if ku <= 0:
                    continue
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
    return dict(const=const, c=coeff, rows=rows, N=N, vars=vars_,
                types=types, groups=groups, nu=nu, n=n, q=q, p=tuple(p))

def to_nonneg_aug(model):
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
        else:
            d = {idx[('Z', u)]: F(1), idx[('W', u)]: F(1)}
        eqs.append((d, F(cnt)))
    return dict(const=model['const'], c=c, rows=rows, eqs=eqs, N=N,
                vars=newvars, groups=groups, nu=nu, q=model['q'],
                p=model['p'], n=model['n'])

def gens_levels(p, q):
    lev = []
    for u in range(1, q):
        cnt = (p[u - 1] - 1) if u == 1 else p[u - 1]
        lev += [u] * cnt
    return lev

def build_indz_raw(p, q, lam=None, mu=None, cellfree=True):
    lev = gens_levels(p, q)
    N = len(lev); n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
    multis = []
    def rec(i, counts, r, S, k1):
        if i == N:
            if r < 2:
                return
            c1 = k1 + 1 - r
            if cellfree:
                tmin = S + min(0, c1)
                tmax = S + r - 1
            else:
                if c1 >= 0:
                    tmin = S + floor_frac(F(c1) * lam)
                else:
                    tmin = S + floor_frac(F(c1) * mu)
                tmax = S + ceil_frac(F(r) - F(r - 1) * lam) - 1
            lo = max(r, tmin, 2); hi = min(q, tmax)
            if lo <= hi:
                multis.append(dict(c=tuple(counts), r=r, S=S, k1=k1,
                                   lo=lo, hi=hi, tmax=tmax))
            return
        for k in range(0, q - r + 1):
            counts.append(k)
            rec(i + 1, counts, r + k, S + lev[i] * k,
                k1 + (k if lev[i] == 1 else 0))
            counts.pop()
    rec(0, [], 0, 0, 0)
    multidx = {M['c']: mi for mi, M in enumerate(multis)}
    vars_ = []
    for mi, M in enumerate(multis):
        for j in range(M['lo'], M['hi'] + 1):
            vars_.append(('z', mi, j))
    zidx = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'z':
            zidx[(v[1], v[2])] = idx
    betavars = set()
    for mi, M in enumerate(multis):
        r = M['r']
        for j in range(M['lo'], M['hi'] + 1):
            betavars.add((r, j))
    for r, j in sorted(betavars):
        vars_.append(('b', r, j))
    bidx = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'b':
            bidx[(v[1], v[2])] = idx
    offX = len(vars_)
    for i in range(N):
        vars_.append(('x', i))
    offA = len(vars_)
    vars_.append(('alpha',))
    Nv = len(vars_)
    const = F(n * (n - 1) * (q - 1) - n * Lp)
    coeff = [F(0)] * Nv
    for idx, v in enumerate(vars_):
        if v[0] == 'b':
            coeff[idx] = F(n * (q - v[2]) - q)
    rows = []
    def add(d, ub):
        dd = {i: F(x) for i, x in d.items() if x != 0}
        if dd:
            rows.append((dd, F(ub)))
    bym = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'z':
            bym.setdefault(v[1], []).append(idx)
    for mi, M in enumerate(multis):
        if mi not in bym:
            continue
        add({i: 1 for i in bym[mi]}, 1)
        lo = M['lo']; tmax = M['tmax']; S = M['S']
        d = {i: F(vars_[i][2] - lo) for i in bym[mi]}
        for gi in range(N):
            if M['c'][gi]:
                d[offX + gi] = d.get(offX + gi, F(0)) - F(M['c'][gi])
        d[offA] = d.get(offA, F(0)) - 1
        add(d, S - lo)
        d = {i: F(tmax - vars_[i][2]) for i in bym[mi]}
        for gi in range(N):
            if M['c'][gi]:
                d[offX + gi] = d.get(offX + gi, F(0)) + F(M['c'][gi])
        d[offA] = d.get(offA, F(0)) + 1
        add(d, tmax - S + 1)
    for mi, M in enumerate(multis):
        c = M['c']; r = M['r']
        if r < 2:
            continue
        for gi in range(N):
            if c[gi] == 0:
                continue
            cp = list(c); cp[gi] -= 1; cp = tuple(cp)
            u_rem = lev[gi]
            if r - 1 == 1:
                k = next(i for i, v in enumerate(cp) if v == 1)
                u_rem2 = lev[k]
                for j in range(M['lo'], M['hi'] + 1):
                    if u_rem == 1:
                        allowed = [j - 1, j - 2]
                    else:
                        allowed = [j - u_rem - 1, j - u_rem, j - u_rem + 1]
                    idx = zidx[(mi, j)]
                    if u_rem2 not in allowed:
                        add({idx: 1}, 0)
            else:
                mi2 = multidx.get(cp)
                for j in range(M['lo'], M['hi'] + 1):
                    if u_rem == 1:
                        allowed = [j - 1, j - 2]
                    else:
                        allowed = [j - u_rem - 1, j - u_rem, j - u_rem + 1]
                    d = {zidx[(mi, j)]: F(1)}
                    if mi2 is not None:
                        for jp in allowed:
                            key = (mi2, jp)
                            if key in zidx:
                                d[zidx[key]] = d.get(zidx[key], F(0)) - F(1)
                    add(d, 0)
    zsum_by_rj = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'z':
            M = multis[v[1]]
            zsum_by_rj.setdefault((M['r'], v[2]), []).append(idx)
    for (r, j), idx in bidx.items():
        d = {idx: F(1)}
        for zi in zsum_by_rj.get((r, j), []):
            d[zi] = d.get(zi, F(0)) - F(1)
        add(d, 0)
    pfull = {j: p[j - 1] for j in range(1, q)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
    Hbeta = {}
    for (r, j), idx in bidx.items():
        for w in range(max(1, j - r + 1), q + 1):
            Hbeta.setdefault((r, w), {})[idx] = 1
    for r in range(2, q + 1):
        d = {idx: F(1) for (rr, j), idx in bidx.items() if rr == r}
        if d:
            add(d, comb(n + r - 2, r))
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hbeta.get((r, w), {})
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hbeta.get((r - 1, w), {})
                e = {}
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r * v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    ia = offA
    lamA = lam if not cellfree else F(0)
    muA = mu if not cellfree else F(1)
    add({ia: 1}, muA); add({ia: -1}, -lamA)
    for gi, u in enumerate(lev):
        ix = offX + gi
        add({ix: 1, ia: 1}, 1)
        if u == 1:
            add({ix: -1}, 0)
        else:
            add({ix: -1, ia: -1}, 0)
    return dict(const=const, c=coeff, rows=rows, N=Nv, vars=vars_,
                multis=multis, lev=lev, n=n, q=q, p=tuple(p),
                offX=offX, offA=offA)

def to_nonneg_indz(model):
    oldvars = model['vars']; Ngen = len(model['lev'])
    zvars = [v for v in oldvars if v[0] in ('z', 'b')]
    newvars = list(zvars)
    idx = {}
    for i, v in enumerate(zvars):
        idx[v] = i
    offZ = len(newvars)
    for i in range(Ngen):
        newvars.append(('Z', i)); newvars.append(('W', i))
        idx[('Z', i)] = offZ + 2 * i; idx[('W', i)] = offZ + 2 * i + 1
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
            return {idx[('Z', i)]: F(1), offA: F(-1)}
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
            eqs.append(({idx[('Z', i)]: F(1), idx[('W', i)]: F(1), offA: F(1)}, F(1)))
        else:
            eqs.append(({idx[('Z', i)]: F(1), idx[('W', i)]: F(1)}, F(1)))
    return dict(const=model['const'], c=c, rows=rows, eqs=eqs, N=N,
                vars=newvars, q=model['q'], p=model['p'], n=model['n'])
