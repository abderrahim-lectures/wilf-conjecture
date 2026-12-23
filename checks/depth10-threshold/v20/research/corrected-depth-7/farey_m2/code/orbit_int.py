#!/usr/bin/env python3
"""Orbit model with integer-scaled variables Y_{O,j}=|O|*zeta_{O,j}
plus exact dual transformation and B&B-compatible nonnegative model."""
from fractions import Fraction as F
from math import comb
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import typewindow as tw
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def parts_at_most(k, b):
    if k == 0:
        return [()]
    if b <= 0:
        return []
    out = []
    def rec(rem, bmax, left, cur):
        if rem == 0:
            out.append(tuple(cur)); return
        if bmax == 0 or left == 0: return
        for a in range(min(rem, bmax), 0, -1):
            cur.append(a); rec(rem - a, a, left - 1, cur); cur.pop()
    rec(k, k, b, [])
    return out


def orbit_size(part, b):
    if not part:
        return 1
    from collections import Counter
    cnt = Counter(part)
    nparts = len(part)
    from math import factorial
    num = factorial(b)
    den = factorial(b - nparts)
    for a, m in cnt.items():
        den *= factorial(m)
    return num // den


def gens_counts(p, q):
    b = {}
    for u in range(1, q):
        cnt = (p[u-1] - 1) if u == 1 else p[u-1]
        if cnt > 0:
            b[u] = cnt
    return b


def build_orbit(p, q, lam=None, mu=None, cellfree=False, eps=0):
    b = gens_counts(p, q)
    levels = sorted(b)
    n = sum(p)
    Lp = sum((j-1)*p[j-1] for j in range(1, q))
    if eps == 'auto':
        eps = F(1, comb(n + q - 1, q))
    eps = F(eps)
    part_cache = {(u, k): parts_at_most(k, b[u]) for u in levels for k in range(0, q+1)}
    orbits = []
    def rec(idx, chosen, r, S, k1):
        if idx == len(levels):
            if r < 2:
                return
            c1 = k1 + 1 - r
            if cellfree:
                tmin = S + min(0, c1); tmax = S + r - 1
            else:
                if c1 >= 0:
                    tmin = S + tw.ffloor(F(c1)*lam)
                else:
                    tmin = S + tw.ffloor(F(c1)*mu)
                tmax = S + tw.fceil(F(r) - F(r-1)*lam) - 1
            lo = max(r, tmin, 2); hi = min(q, tmax)
            if lo <= hi:
                osize = 1
                sig = []
                for u, part in zip(levels, chosen):
                    if part:
                        osize *= orbit_size(part, b[u])
                        sig.append((u, sum(part)))
                orbits.append(dict(parts=tuple(chosen), r=r, S=S, k1=k1,
                                   lo=lo, hi=hi, tmax=tmax, osize=osize,
                                   sig=tuple(sig)))
            return
        u = levels[idx]
        for k in range(0, q - r + 1):
            for part in part_cache[(u, k)]:
                chosen.append(part)
                rec(idx+1, chosen, r+k, S+u*k, k1 + (k if u == 1 else 0))
                chosen.pop()
    rec(0, [], 0, 0, 0)
    oidx = {O['parts']: i for i, O in enumerate(orbits)}
    # variables: Y[oi,j] >= 0 (<= osize via row), beta[r,j] >= 0, X[u] free, alpha >=0
    vars_ = []
    yidx = {}
    for oi, O in enumerate(orbits):
        for j in range(O['lo'], O['hi']+1):
            yidx[(oi, j)] = len(vars_)
            vars_.append(('Y', oi, j))
    bset = set()
    for oi, O in enumerate(orbits):
        for j in range(O['lo'], O['hi']+1):
            bset.add((O['r'], j))
    for (r, j) in sorted(bset):
        vars_.append(('b', r, j))
    bidx = {v[1:]: i for i, v in enumerate(vars_) if v[0] == 'b'}
    offX = len(vars_)
    for u in levels:
        vars_.append(('X', u))
    xidx = {u: offX + i for i, u in enumerate(levels)}
    offA = len(vars_)
    vars_.append(('alpha',))
    Nv = len(vars_)
    const = F(n*(n-1)*(q-1) - n*Lp)
    coeff = [F(0)] * Nv
    for i, v in enumerate(vars_):
        if v[0] == 'b':
            coeff[i] = F(n*(q - v[2]) - q)
    rows = []
    def add(d, ub):
        dd = {i: F(x) for i, x in d.items() if x != 0}
        if dd:
            rows.append((dd, F(ub)))
    ia = offA
    for oi, O in enumerate(orbits):
        lo, hi, S, tmax, osize = O['lo'], O['hi'], O['S'], O['tmax'], O['osize']
        ys = [yidx[(oi, j)] for j in range(lo, hi+1)]
        # sum_j Y <= osize  (per labeled multiset sum zeta <=1)
        add({i: F(1) for i in ys}, osize)
        # C1 (* osize): sum (j-lo) Y - sum_u osize*(k_u/b_u) X_u - osize*alpha <= osize*(S-lo)
        d = {yidx[(oi, j)]: F(j - lo) for j in range(lo, hi+1)}
        for u, part in zip(levels, O['parts']):
            k = sum(part)
            if k:
                d[xidx[u]] = d.get(xidx[u], F(0)) - F(osize * k, b[u])
        d[ia] = d.get(ia, F(0)) - F(osize)
        add(d, F(osize) * (S - lo))
        # C2 (* osize): sum (tmax-j) Y + sum_u osize*k_u/b_u X_u + osize alpha <= osize*(tmax-S+1)
        d = {yidx[(oi, j)]: F(tmax - j) for j in range(lo, hi+1)}
        for u, part in zip(levels, O['parts']):
            k = sum(part)
            if k:
                d[xidx[u]] = d.get(xidx[u], F(0)) + F(osize * k, b[u])
        d[ia] = d.get(ia, F(0)) + F(osize)
        add(d, F(osize) * (tmax - S + 1 - eps))
    # downward closure: Y_O/|O| <= sum Y_O'/|O'|  ->  Y_O - sum (|O|/|O'|) Y_O' <= 0
    for oi, O in enumerate(orbits):
        r = O['r']; osize = O['osize']
        for li, (u, part) in enumerate(zip(levels, O['parts'])):
            if not part: continue
            for a in sorted(set(part)):
                pl = list(part); pl.remove(a)
                if a - 1 > 0: pl.append(a - 1)
                pl.sort(reverse=True)
                newparts = list(O['parts']); newparts[li] = tuple(pl)
                newparts = tuple(newparts)
                for j in range(O['lo'], O['hi']+1):
                    if r - 1 == 1:
                        u2 = None
                        for lj, (uu, pp) in enumerate(zip(levels, newparts)):
                            if sum(pp) == 1:
                                u2 = uu; break
                        allowed = ([j-1, j-2] if u == 1 else [j-u-1, j-u, j-u+1])
                        if u2 is not None and u2 not in allowed:
                            add({yidx[(oi, j)]: F(1)}, 0)
                    else:
                        oi2 = oidx.get(newparts)
                        allowed = ([j-1, j-2] if u == 1 else [j-u-1, j-u, j-u+1])
                        d = {yidx[(oi, j)]: F(1)}
                        if oi2 is not None:
                            O2 = orbits[oi2]; osize2 = O2['osize']
                            for jp in allowed:
                                key = (oi2, jp)
                                if key in yidx:
                                    d[yidx[key]] = d.get(yidx[key], F(0)) - F(osize, osize2)
                        add(d, 0)
    # beta <= sum_O Y_{O,j}
    ysum = {}
    for oi, O in enumerate(orbits):
        for j in range(O['lo'], O['hi']+1):
            ysum.setdefault((O['r'], j), []).append(yidx[(oi, j)])
    for (r, j), bi in bidx.items():
        d = {bi: F(1)}
        for yi in ysum.get((r, j), []):
            d[yi] = d.get(yi, F(0)) - 1
        add(d, 0)
    # degree caps on beta
    for r in range(2, q+1):
        d = {bi: F(1) for (rr, j), bi in bidx.items() if rr == r}
        if d:
            add(d, comb(n+r-2, r))
    # Macaulay bands on beta
    pfull = {j: p[j-1] for j in range(1, q)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q-1)+1)) - 1
    Hbeta = {}
    for (r, j), bi in bidx.items():
        for w in range(max(1, j - r + 1), q+1):
            Hbeta.setdefault((r, w), {})[bi] = 1
    for w in range(1, q+1):
        H1 = h1(w)
        for r in range(2, q+1):
            cur = Hbeta.get((r, w), {})
            if r == 2:
                if cur:
                    add({i: 2*v for i, v in cur.items()}, (H1+1)*H1)
            else:
                prev = Hbeta.get((r-1, w), {})
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r*v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1 + r - 1)*v
                add(e, 0)
    # alpha, X bounds
    lamA = lam if not cellfree else F(0)
    muA = mu if not cellfree else F(1)
    add({ia: 1}, muA)
    add({ia: -1}, -lamA)
    for u in levels:
        ix = xidx[u]; cnt = b[u]
        add({ix: 1, ia: cnt}, cnt)       # X_u <= cnt*(1-alpha)
        if u == 1:
            add({ix: -1}, 0)             # X_u >= 0
        else:
            add({ix: -1, ia: -cnt}, 0)   # X_u >= -cnt*alpha
    return dict(const=const, c=coeff, rows=rows, N=Nv, vars=vars_,
                orbits=orbits, levels=levels, b=b, n=n, q=q, p=tuple(p),
                offX=offX, offA=offA)


def to_nonneg(model):
    """Nonnegative reformulation: split X_u via Z,W with eqs.
    Keep Y,b names (integer candidates); alpha>=0."""
    oldvars = model['vars']
    newvars = [v for v in oldvars if v[0] in ('Y', 'b')]
    idx = {v: i for i, v in enumerate(newvars)}
    offZ = len(newvars)
    for u in model['levels']:
        newvars.append(('Z', u)); newvars.append(('W', u))
        idx[('Z', u)] = offZ + 2 * model['levels'].index(u)
        idx[('W', u)] = offZ + 2 * model['levels'].index(u) + 1
    offA = len(newvars)
    newvars.append(('alpha',)); idx[('alpha',)] = offA
    N = len(newvars)
    b = model['b']
    def expr(v):
        if v[0] in ('Y', 'b'):
            return {idx[v]: F(1)}
        if v[0] == 'X':
            u = v[1]
            if u == 1:
                return {idx[('Z', 1)]: F(1)}
            d = {idx[('Z', u)]: F(1), offA: F(-b[u])}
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
    for u in model['levels']:
        cnt = b[u]
        if u == 1:
            d = {idx[('Z', 1)]: F(1), idx[('W', 1)]: F(1), offA: F(cnt)}
            eqs.append((d, F(cnt)))
        else:
            d = {idx[('Z', u)]: F(1), idx[('W', u)]: F(1)}
            eqs.append((d, F(cnt)))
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
    A_eq = csr_matrix((datae, (rie, cie)), shape=(ne, N)).tocsc() if ne else None
    c = np.array([float(x) for x in nm['c']])
    res = linprog(c, A_ub=A_ub, b_ub=ub, A_eq=A_eq, b_eq=(beq if ne else None),
                  bounds=[(0, None)] * N, method='highs')
    if not res.success:
        return None, None, None, None
    return (float(nm['const']) + res.fun, list(res.x),
            list(res.ineqlin.marginals),
            list(res.eqlin.marginals) if ne else [])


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


if __name__ == '__main__':
    import time
    from fractions import Fraction as F
    for q, p, lam, mu, tgt in [
        (8, [2,2,0,0,0,0,0], F(6,7), F(1), -117),
        (12, [1,4,0,0,0,0,0,0,0,0,0], F(1,6), F(2,11), -1368),
    ]:
        t0=time.time(); m=build_orbit(p,q,lam=lam,mu=mu); nm=to_nonneg(m)
        val=solve_float_nm(nm)[0]
        print(q,p[:4],'N',m['N'],'nmN',nm['N'],'val',val,'target',tgt,'t',round(time.time()-t0,2))
