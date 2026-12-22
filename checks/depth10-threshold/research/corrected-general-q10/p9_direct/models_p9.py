#!/usr/bin/env python3
"""Probe: generalize the Q=10 base relaxation to profiles p=(p1..p9) with p9>0."""
from fractions import Fraction as F
from math import comb
import numpy as np, highspy
from scipy.sparse import csr_matrix

Q = 10
NLEV = Q - 1  # p_1..p_9

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)
def Phi(n, q=Q): return n*n - comb(n+q-2, q-1)
def Bfun(n, q=Q): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1, q+1))
def Kfun(n, q=Q): return n*(n-1)*(q-1) + comb(n+q-2, q-1) - n*n

BPS = sorted(set(F(a, b) for b in range(1, Q) for a in range(b + 1)))
def cell_list():
    out = []
    for i in range(len(BPS) - 1):
        a, b = BPS[i], BPS[i+1]
        out.append((a, a, False)); out.append((a, b, True))
    return out

def profile_data(p):
    n = sum(p)
    Lp = sum((j-1)*p[j-1] for j in range(1, Q))
    b = {1: p[0]-1}
    for j in range(2, Q):
        b[j] = p[j-1]
    b = {j: v for j, v in b.items() if v > 0}
    return n, Lp, b

def enumerate_types(p):
    n, Lp, b = profile_data(p)
    supports = sorted(b)
    cand = []
    for r in range(2, Q+1):
        Smax = Q + r - 1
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
                S2 = S + u*k
                if k > 0: cnt[u] = cnt.get(u, 0) + k
                if S2 + (rem-k)*nxt <= Smax:
                    rec(idx+1, rem-k, S2, cnt)
                if k > 0:
                    if cnt[u] == k: del cnt[u]
                    else: cnt[u] -= k
        rec(0, r, 0, {})
    return n, Lp, b, cand

def build_model(p, lam, mu, is_open):
    n, Lp, b, cand = enumerate_types(p)
    fl_lam = {c: ffloor(F(c)*lam) for c in range(-2*Q, 2*Q+2)}
    fl_mu = {c: ffloor(F(c)*mu) for c in range(-2*Q, 2*Q+2)}
    tmax_add = {r: fceil(F(r) - F(r-1)*lam) - 1 for r in range(2, Q+1)}
    types = []
    for (r, cntt, cap, S, c1) in cand:
        tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
        tmax = S + tmax_add[r]
        lo = max(r, tmin, 2); hi = min(Q, tmax)
        if lo <= hi: types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5]+1): vars_.append((ti, j))
    N = len(vars_)
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
    const = F(Kfun(n)) - n*Lp + lam*n + extra
    coeff = [F(n*(Q-j) - Q) + lam for (ti, j) in vars_]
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
    for r in range(2, Q+1):
        if r in byr: add({i: 1 for i in byr[r]}, comb(n+r-2, r))
    pfull = {j: p[j-1] for j in range(1, Q)}
    def h1(w): return sum(pfull.get(j, 0) for j in range(1, min(w, Q-1)+1)) - 1
    Hcache = {(r, w): {} for w in range(1, Q+1) for r in range(2, Q+1)}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(max(1, j-r+1), Q+1): Hcache[(r, w)][i] = 1
    for w in range(1, Q+1):
        H1 = h1(w)
        for r in range(2, Q+1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur: add({i: 2*v for i, v in cur.items()}, (H1+1)*H1)
            else:
                prev = Hcache[(r-1, w)]
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r*v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1+r-1)*v
                add(e, 0)
    return dict(const=const, c=coeff, rows=rows, N=N, n=n, p=tuple(p), Lp=Lp)

def solve_float(model):
    rows = model['rows']; N = model['N']; M = len(rows)
    if N == 0: return float(model['const'])
    data=[]; ri=[]; ci=[]; ub=np.zeros(M)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): ri.append(i); ci.append(k); data.append(float(v))
        ub[i]=float(u)
    A = csr_matrix((data,(ri,ci)), shape=(M,N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    lp = highspy.HighsLp()
    lp.num_col_=N; lp.num_row_=M; lp.col_cost_=c
    lp.col_lower_=np.zeros(N); lp.col_upper_=np.full(N,1e30)
    lp.row_lower_=np.full(M,-1e30); lp.row_upper_=ub
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32)
    lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.passModel(lp); h.run()
    try: return float(model['const']) + float(h.getObjectiveValue())
    except Exception: return None

