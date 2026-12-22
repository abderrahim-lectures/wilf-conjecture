#!/usr/bin/env python3
"""Exact rational dual certificates for q=10, n=10, profiles with p_9>0.

The base relaxation of results/depth9-all-profiles.md section 2.1 generalised
to profiles p=(p_1,...,p_9) (levels 1..9): same type/level windows, degree
caps and condensed Macaulay bands, objective lower bound on G_10=W_0-Phi_10(n).
Floating point (HiGHS) is only the dual oracle; every saved dual is re-checked
in exact Fraction arithmetic before being written.
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import models_p9 as M

DENS = (10**2, 10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**12, 10**15)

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
    N = model['N']; rows = model['rows']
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

def rationalize(model, marg, target=F(-1)):
    nrow = len(model['rows'])
    raw = [0.0 if abs(float(v)) < 1e-11 else float(v) for v in marg]
    for i, v in enumerate(raw):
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
    """all profiles (p_1..p_{q-1}) with p_1>=1, sum=n, p_{q-1}>0."""
    def rec(level, rem):
        if level == q - 1:
            yield (rem,); return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def work_profile(args):
    p, cells = args
    out = []; bad = []
    n = sum(p)
    shift = M.Phi(n) - M.Bfun(n)
    target = F(-1) - shift
    for (lam, mu, op) in cells:
        model = M.build_model(p, lam, mu, op)
        val, marg = solve_float(model)
        y = lb = None
        if marg is not None:
            y, lb = rationalize(model, marg, target)
        if y is None:
            bad.append(dict(p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            float_val=None if val is None else float(val)))
        else:
            out.append(dict(n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            y=y, lb=[int(lb.numerator), int(lb.denominator)]))
    return p, out, bad

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--bad', default=None)
    a = ap.parse_args()
    cells = M.cell_list()
    profs = [p for p in profiles_p9(10) if p[-1] > 0]
    profs = profs[a.start:(a.start + a.limit) if a.limit else len(profs)]
    tasks = [(p, cells) for p in profs]
    t0 = time.time(); ncert = 0; allbad = []; done = 0
    with gzip.open(a.out, 'wt') as fout, Pool(a.procs) as pool:
        for p, out, bad in pool.imap_unordered(work_profile, tasks, chunksize=1):
            done += 1
            for rec in out:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n'); ncert += 1
            allbad.extend(bad)
            if bad:
                print('BAD', bad[:2], flush=True)
            if done % 50 == 0 or done == len(tasks):
                print('p9 direct n=10 profiles %d/%d certs %d bad %d elapsed %.1fs' % (
                    done, len(tasks), ncert, len(allbad), time.time() - t0), flush=True)
    print('DONE profiles', done, 'certs', ncert, 'bad', len(allbad), 'time %.1f' % (time.time() - t0), flush=True)
    if a.bad:
        json.dump(allbad, open(a.bad, 'w'))

if __name__ == '__main__':
    main()
