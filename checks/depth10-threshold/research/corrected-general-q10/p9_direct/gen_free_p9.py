#!/usr/bin/env python3
"""Cell-free exact dual certificates for q=10, n=10, p_9>0 profiles.

For a profile p=(p_1,...,p_9) (levels 1..9), consider the relaxation with
lambda-free windows

    j in [ max(r, S_tau + min(0, c1), 2), min(q, S_tau + r - 1) ]
    c1 = n_1(tau) + 1 - r,

type capacities c_tau, degree caps B_r=C(n+r-2,r), condensed Macaulay bands
(in which h_1^{(w)} = sum_{j<=min(w,9)} p_j - 1), and objective bound

    Lin0 = K_10(n) - n L_p + sum_{tau,j} (n(10-j)-10) x_{tau,j}.

This relaxation is valid for every numerical semigroup of depth 10 with
profile p (any rho/m in [0,1)), because for every cell the type window is
contained in the lambda-free window and rho >= 0.  Hence a dual certificate
with exact lower bound > -1 proves W_0(S) - Phi_10(n) > -1, i.e.
W_0(S) >= B_10(n) by integrality (B_10(10)=Phi_10(10)).

Floating point is used only as the dual oracle; every saved dual is
re-verified in exact Fraction arithmetic.
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from math import comb
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import models_p9 as M

Q = 10

def build_free(p):
    n, Lp, b = M.profile_data(p)
    n_, Lp_, b_, cand = M.enumerate_types(p)
    types = []
    for (r, cntt, cap, S, c1) in cand:
        tmin = S + min(0, c1)
        tmax = S + r - 1
        lo = max(r, tmin, 2); hi = min(Q, tmax)
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)
    const = F(M.Kfun(n)) - n * Lp
    coeff = [F(n * (Q - j) - Q) for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, ub))
    bytype = {}
    for i, (ti, j) in enumerate(vars_):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype:
            add({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, Q + 1):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    pfull = {j: p[j - 1] for j in range(1, Q)}
    def h1(w):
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
    return dict(const=const, c=coeff, rows=rows, N=N, n=n, p=tuple(p), Lp=Lp)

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

def exact_verify(model, y):
    rows = model['rows']
    acc = {}; dobj = F(0)
    seen = set()
    for ri, num, den in y:
        if ri in seen: raise AssertionError(('dup', ri))
        seen.add(ri)
        if num > 0: raise AssertionError(('pos', ri))
        yi = F(num, den)
        d, ub = rows[ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            nv = acc.get(k, F(0)) + yi * F(a)
            if nv: acc[k] = nv
            elif k in acc: del acc[k]
    for k, v in acc.items():
        if v > model['c'][k]:
            raise AssertionError(('infeasible', k, v, model['c'][k]))
    return model['const'] + dobj

DENS = (10**2, 10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**12, 10**15)

def rationalize(model, marg, target=F(-1)):
    raw = [0.0 if abs(float(v)) < 1e-11 else float(v) for v in marg]
    for v in raw:
        if v > 1e-9:
            return None, None
    for D in DENS:
        y = []
        for i, v in enumerate(raw):
            if v == 0.0: continue
            q = F(v).limit_denominator(D)
            if q > 0: q = F(0)
            if q != 0:
                y.append([i, int(q.numerator), int(q.denominator)])
        try:
            lb = exact_verify(model, y)
            if lb > target:
                return y, lb
        except AssertionError:
            continue
    return None, None

def profiles_p9(n, q=10):
    def rec(level, rem):
        if level == q - 1:
            yield (rem,); return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def work(args):
    p, target = args
    n = sum(p)
    model = build_free(p)
    val, marg = solve_float(model)
    if marg is None:
        return p, None, val
    y, lb = rationalize(model, marg, target)
    if y is None:
        return p, None, val
    return p, dict(n=n, p=list(p), y=y, lb=[int(lb.numerator), int(lb.denominator)]), val

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--n', type=int, default=10)
    a = ap.parse_args()
    profs = [p for p in profiles_p9(a.n) if p[-1] > 0]
    target = F(-1) - (M.Phi(a.n) - M.Bfun(a.n))
    tasks = [(p, target) for p in profs]
    t0 = time.time(); ncert = 0; bad = []; done = 0
    with gzip.open(a.out, 'wt') as fout, Pool(a.procs) as pool:
        for p, rec, val in pool.imap_unordered(work, tasks, chunksize=4):
            done += 1
            if rec is None:
                bad.append(dict(p=list(p), float_val=val))
                print('BAD', p, val, flush=True)
            else:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n'); ncert += 1
            if done % 1000 == 0 or done == len(tasks):
                print('free p9 n=%d profiles %d/%d certs %d bad %d elapsed %.1fs' % (
                    a.n, done, len(tasks), ncert, len(bad), time.time() - t0), flush=True)
    print('DONE n=%d profiles %d certs %d bad %d time %.1f' % (a.n, done, ncert, len(bad), time.time() - t0), flush=True)

if __name__ == '__main__':
    main()
