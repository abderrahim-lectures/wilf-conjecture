#!/usr/bin/env python3
"""Q-parameterised base relaxation (types/levels/condensed Macaulay bands).

Profiles p=(p_1,...,p_{Q-2}) with p_1>=1, sum=n, p_{Q-1}=0 (base case).
Exact Fraction arithmetic; no floating point here.
"""
from fractions import Fraction as F
from math import comb

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def Phi(q, n): return n*n - comb(n+q-2, q-1)
def Bfun(q, n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1, q+1))
def Kfun(q, n): return n*(n-1)*(q-1) + comb(n+q-2, q-1) - n*n

def bps(q):
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b+1)))

def cell_list(q):
    B = bps(q)
    out = []
    for i in range(len(B)-1):
        a, b = B[i], B[i+1]
        out.append((a, a, False)); out.append((a, b, True))
    return out

def profiles(n, q):
    """p_1+...+p_{q-2}=n, p_1>=1."""
    def rec(level, rem):
        if level == q-2:
            yield (rem,); return
        for v in range(rem+1):
            for tail in rec(level+1, rem-v):
                yield (v,)+tail
    for p1 in range(1, n+1):
        for rest in rec(2, n-p1):
            yield (p1,)+rest

def profile_cache(p, q):
    n = sum(p)
    Lp = sum((j-1)*p[j-1] for j in range(1, q-1))
    b = {1: p[0]-1}
    for j in range(2, q-1):
        b[j] = p[j-1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    for r in range(2, q+1):
        Smax = q + r - 1
        def rec(idx, rem, S, cnt):
            if rem == 0:
                c1 = cnt.get(1, 0) + 1 - r
                cap = 1
                for u, k in cnt.items(): cap *= comb(b[u]+k-1, k)
                cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(supports): return
            if S + rem*supports[idx] > Smax: return
            u = supports[idx]
            nxt = supports[idx+1] if idx+1 < len(supports) else 1
            for k in range(rem+1):
                if k > 0: cnt[u] = cnt.get(u, 0) + k
                S2 = S + u*k
                if S2 + (rem-k)*nxt <= Smax:
                    rec(idx+1, rem-k, S2, cnt)
                if k > 0:
                    if cnt[u] == k: del cnt[u]
                    else: cnt[u] -= k
        rec(0, r, 0, {})
    return dict(n=n, Lp=Lp, b=b, cand=cand)

def base_model(p, lam, mu, is_open, q, cache=None):
    if cache is None:
        cache = profile_cache(p, q)
    n = cache['n']; Lp = cache['Lp']; b = cache['b']
    fl_lam = {c: ffloor(F(c)*lam) for c in range(-2*q, 2*q+2)}
    fl_mu = {c: ffloor(F(c)*mu) for c in range(-2*q, 2*q+2)}
    tmax_add = {r: fceil(F(r) - F(r-1)*lam) - 1 for r in range(2, q+1)}
    types = []
    for (r, cntt, cap, S, c1) in cache['cand']:
        tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
        tmax = S + tmax_add[r]
        lo = max(r, tmin, 2); hi = min(q, tmax)
        if lo <= hi: types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5]+1): vars_.append((ti, j))
    N = len(vars_)
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
    const = F(Kfun(q, n)) - n*Lp + lam*n + extra
    coeff = [F(n*(q-j) - q) + lam for (ti, j) in vars_]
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
    for r in range(2, q+1):
        if r in byr: add({i: 1 for i in byr[r]}, comb(n+r-2, r))
    pfull = {j: p[j-1] for j in range(1, q-1)}
    def h1(w): return sum(pfull.get(j, 0) for j in range(1, min(w, q-1)+1)) - 1
    Hcache = {(r, w): {} for w in range(1, q+1) for r in range(2, q+1)}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(max(1, j-r+1), q+1): Hcache[(r, w)][i] = 1
    for w in range(1, q+1):
        H1 = h1(w)
        for r in range(2, q+1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur: add({i: 2*v for i, v in cur.items()}, (H1+1)*H1)
            else:
                prev = Hcache[(r-1, w)]
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r*v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1+r-1)*v
                add(e, 0)
    return dict(const=const, c=coeff, rows=rows, N=N, n=n, p=tuple(p), Lp=Lp, q=q)

def solve_float(model):
    import numpy as np, highspy
    from scipy.sparse import csr_matrix
    rows = model['rows']; N = model['N']; nrow = len(rows)
    if N == 0:
        return float(model['const']), np.zeros(nrow)
    data = []; ri = []; ci = []; ub = np.zeros(nrow)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(nrow, N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    lp = highspy.HighsLp()
    lp.num_col_ = N; lp.num_row_ = nrow; lp.col_cost_ = c
    lp.col_lower_ = np.zeros(N); lp.col_upper_ = np.full(N, 1e30)
    lp.row_lower_ = np.full(nrow, -1e30); lp.row_upper_ = ub
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32)
    lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.passModel(lp); h.run()
    try:
        sol = h.getSolution()
        val = float(model['const']) + float(h.getObjectiveValue())
        marg = np.array(sol.row_dual)
    except Exception:
        return None, None
    return val, marg
