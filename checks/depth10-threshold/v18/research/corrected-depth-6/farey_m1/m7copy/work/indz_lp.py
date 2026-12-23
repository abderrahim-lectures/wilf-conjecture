#!/usr/bin/env python3
"""Individual active-multiset downward-closure LP.

Variables z[c,j] for each labeled multiset c over the N=n-1 primitive
generators (sizes r>=2, level window), beta[r,j] for Apéry counts, x_i
individual offsets, alpha.  Valid constraints:
  sum_j z[c,j] <= 1
  C1/C2 floor bounds for each c (cap=1)
  downward closure z[c,j] <= sum_{j'} z[c-e_i,j'] (or 0/1 for size 1)
  beta[r,j] <= sum_{|c|=r} z[c,j]
  Macaulay bands on beta
  x_i bounds from levels and alpha cell bounds.
All exact Fraction; LP oracle only.
"""
from fractions import Fraction as F
from math import comb
import sys
sys.path.insert(0, '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-depth-4/audit_m8_support_farey/scripts')
import typewindow as tw
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def gens_levels(p, q):
    lev = []
    for u in range(1, q):
        cnt = (p[u-1] - 1) if u == 1 else p[u-1]
        lev += [u] * cnt
    return lev


def build_indz(p, q, lam=None, mu=None, cellfree=True):
    lev = gens_levels(p, q)
    N = len(lev); n = sum(p)
    Lp = sum((j-1)*p[j-1] for j in range(1, q))
    # enumerate count vectors c with r>=2 and nonempty window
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
                    tmin = S + tw.ffloor(F(c1)*lam)
                else:
                    tmin = S + tw.ffloor(F(c1)*mu)
                tmax = S + tw.fceil(F(r) - F(r-1)*lam) - 1
            lo = max(r, tmin, 2); hi = min(q, tmax)
            if lo <= hi:
                multis.append(dict(c=tuple(counts), r=r, S=S, k1=k1,
                                   lo=lo, hi=hi, tmax=tmax))
            return
        # bound k so level sum S+lev[i]*k <= some max (q + 2*maxrho?)
        # window lo requires tmin<=q; keep k <= q (safe)
        for k in range(0, q - r + 1):
            counts.append(k)
            rec(i+1, counts, r+k, S+lev[i]*k, k1 + (k if lev[i]==1 else 0))
            counts.pop()
    rec(0, [], 0, 0, 0)
    multidx = {M['c']: mi for mi, M in enumerate(multis)}
    # variables z, beta, x, alpha
    vars_ = []
    for mi, M in enumerate(multis):
        for j in range(M['lo'], M['hi'] + 1):
            vars_.append(('z', mi, j))
    zidx = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'z':
            zidx[(v[1], v[2])] = idx
    # beta variables: for r=2..q and j=2..q (only j where some z size r level j)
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
    const = F(n*(n-1)*(q-1) - n*Lp)
    coeff = [F(0)] * Nv
    for idx, v in enumerate(vars_):
        if v[0] == 'b':
            coeff[idx] = F(n*(q - v[2]) - q)
    rows = []
    def add(d, ub):
        dd = {i: F(x) for i, x in d.items() if x != 0}
        if dd:
            rows.append((dd, F(ub)))
    # z sum <=1 and C1/C2 per multiset
    bym = {}
    for idx, v in enumerate(vars_):
        if v[0] == 'z':
            bym.setdefault(v[1], []).append(idx)
    for mi, M in enumerate(multis):
        if mi not in bym:
            continue
        add({i: 1 for i in bym[mi]}, 1)
        lo = M['lo']; tmax = M['tmax']; S = M['S']
        # C1: sum (j-lo) z - sum c_i x_i - alpha <= S - lo
        d = {i: F(vars_[i][2] - lo) for i in bym[mi]}
        for gi in range(N):
            if M['c'][gi]:
                d[offX + gi] = d.get(offX + gi, F(0)) - F(M['c'][gi])
        d[offA] = d.get(offA, F(0)) - 1
        add(d, S - lo)
        # C2: sum (tmax-j) z + sum c_i x_i + alpha <= tmax - S + 1
        d = {i: F(tmax - vars_[i][2]) for i in bym[mi]}
        for gi in range(N):
            if M['c'][gi]:
                d[offX + gi] = d.get(offX + gi, F(0)) + F(M['c'][gi])
        d[offA] = d.get(offA, F(0)) + 1
        add(d, tmax - S + 1)
    # downward closure
    for mi, M in enumerate(multis):
        c = M['c']; r = M['r']
        if r < 2:
            continue
        for gi in range(N):
            if c[gi] == 0:
                continue
            # remove one copy of generator gi
            cp = list(c); cp[gi] -= 1; cp = tuple(cp)
            u_rem = lev[gi]
            if r - 1 == 1:
                # remaining single generator type
                k = next(i for i, v in enumerate(cp) if v == 1)
                u_rem2 = lev[k]
                for j in range(M['lo'], M['hi'] + 1):
                    if u_rem == 1:
                        allowed = [j-1, j-2]
                    else:
                        allowed = [j - u_rem - 1, j - u_rem, j - u_rem + 1]
                    idx = zidx[(mi, j)]
                    if u_rem2 not in allowed:
                        add({idx: 1}, 0)
                    # else no constraint (<=1)
            else:
                mi2 = multidx.get(cp)
                for j in range(M['lo'], M['hi'] + 1):
                    if u_rem == 1:
                        allowed = [j-1, j-2]
                    else:
                        allowed = [j - u_rem - 1, j - u_rem, j - u_rem + 1]
                    d = {zidx[(mi, j)]: F(1)}
                    if mi2 is not None:
                        for jp in allowed:
                            key = (mi2, jp)
                            if key in zidx:
                                d[zidx[key]] = d.get(zidx[key], F(0)) - F(1)
                    add(d, 0)
    # beta <= sum z per r,j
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
    # degree caps and Macaulay bands on beta (same as typewindow)
    pfull = {j: p[j-1] for j in range(1, q)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q-1) + 1)) - 1
    # Hcache over beta indent (r,w): beta[r,j] appears if D<=r+w-1
    Hbeta = {}
    for (r, j), idx in bidx.items():
        for w in range(max(1, j - r + 1), q + 1):
            Hbeta.setdefault((r, w), {})[idx] = 1
    for r in range(2, q + 1):
        if any(j == r for (rr, j) in bidx if rr == r):
            pass
        # degree cap sum_j beta[r,j] <= B_r
        d = {idx: F(1) for (rr, j), idx in bidx.items() if rr == r}
        if d:
            add(d, comb(n + r - 2, r))
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hbeta.get((r, w), {})
            if r == 2:
                if cur:
                    add({i: 2*v for i, v in cur.items()}, (H1 + 1)*H1)
            else:
                prev = Hbeta.get((r-1, w), {})
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r*v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1 + r - 1)*v
                add(e, 0)
    # x bounds and alpha cell
    ia = offA
    lamA = lam if not cellfree else F(0)
    muA = mu if not cellfree else F(1)
    add({ia: 1}, muA); add({ia: -1}, -lamA)
    for gi, u in enumerate(lev):
        ix = offX + gi
        add({ix: 1, ia: 1}, 1)  # x_i + alpha <=1
        if u == 1:
            add({ix: -1}, 0)     # x_i >=0
        else:
            add({ix: -1, ia: -1}, 0)  # x_i + alpha >=0
    return dict(const=const, c=coeff, rows=rows, N=Nv, vars=vars_,
                multis=multis, lev=lev, n=n, q=q, p=tuple(p),
                offX=offX, offA=offA)


def solve_float(model):
    N = model['N']; rows = model['rows']; nr = len(rows)
    if N == 0:
        return None, None, None
    data = []; ri = []; ci = []; ub = np.zeros(nr)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(nr, N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    bnds = []
    for v in model['vars']:
        if v[0] in ('z', 'b', 'alpha'): bnds.append((0, None))
        else: bnds.append((None, None))
    res = linprog(c, A_ub=A, b_ub=ub, bounds=bnds, method='highs')
    if not res.success:
        return None, None, None
    return float(model['const']) + res.fun, list(res.ineqlin.marginals), list(res.x)


if __name__ == '__main__':
    from fractions import Fraction as F
    tests = [
        (7, [2,2,0,0,0,0], F(4,5), F(5,6), -80),
        (7, [1,3,0,0,0,0], F(1,2), F(3,5), -80),
        (8, [3,1,0,0,0,0,0], F(3,5), F(2,3), -116),
        (9, [2,2,1,0,0,0,0,0], F(1,2), F(5,9), -161),
    ]
    for q, p, lam, mu, H in tests:
        import time; t0=time.time()
        m = build_indz(p, q, lam=lam, mu=mu, cellfree=False)
        val, _, _ = solve_float(m)
        print(q, p[:4], 'N', m['N'], 'rows', len(m['rows']),
              'val', round(val, 3) if val is not None else None,
              'H-1', H-1, 'OK' if val is not None and val > H-1 else '', 't', round(time.time()-t0,2))
