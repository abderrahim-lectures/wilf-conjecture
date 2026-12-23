#!/usr/bin/env python3
"""Exact scaled-integer dual certificates from HiGHS LP marginals.

Float LP is used only as a discovery oracle.  Given row marginals y<=0 of the
cell-free base relaxation, we scale by an integer D, round to integers Z_i>=0
(y_i = -Z_i/D), and repair all constraints by increasing ONLY the type-cap
row multipliers, which affect disjoint variable blocks.  This yields an
exact rational dual y with denominator D, checked in exact integer arithmetic
on every coordinate before saving.  No floating point enters any assertion.
"""
import os, sys, json, time, argparse
from fractions import Fraction as F
from math import comb
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.dont_write_bytecode = True
for _p in [os.path.join(ROOT, '.ultramath/smxy1oera/m5'),
           os.path.join(ROOT, 'research/homology-resolutions-3'),
           os.path.join(ROOT, 'research/corrected-q1112'),
           os.path.join(ROOT, 'research/corrected-general-q10/q11_q12')]:
    sys.path.insert(0, _p)
import model_free as MF
import numpy as np
from scipy.sparse import csr_matrix
import highspy

Q = 28

def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def solve_float_highs(model):
    rows = model['rows']; N = model['N']; nrow = len(rows)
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
    if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
        return None, None
    sol = h.getSolution()
    return float(model['const']) + float(h.getObjectiveValue()), np.array(sol.row_dual)


def try_scale(model, zfloat, D, mode, shift):
    q = model['q']; p = tuple(model['p']); n = sum(p)
    rows = model['rows']; N = model['N']; M = len(rows)
    # type structure from profile cache (same order as build_free types)
    cache = MF.profile_cache(p, q)
    types = []
    for (r, cntt, cap, S, c1) in cache['cand']:
        lo = max(r, S + min(0, c1), 2); hi = min(q, S + r - 1)
        if lo <= hi:
            types.append((r, cap, lo, hi))
    # variable block ranges per type
    var_type = [0] * N
    pos = 0
    for ti, (r, cap, lo, hi) in enumerate(types):
        cnt = hi - lo + 1
        for k in range(pos, pos + cnt):
            var_type[k] = ti
        pos += cnt
    assert pos == N, (pos, N)
    # integer scale
    if mode == 'round':
        Z = [max(0, int(round(D * float(v)))) for v in zfloat]
    elif mode == 'floor':
        Z = [max(0, int(np.floor(D * float(v)))) for v in zfloat]
    else:
        Z = [max(0, int(np.ceil(D * float(v)))) for v in zfloat]
    # exact LHS accumulations
    lhs = [0] * N
    for i, (d, ub) in enumerate(rows):
        Zi = Z[i]
        if Zi:
            for k, a in d.items():
                if a:
                    lhs[k] += Zi * int(a)
    # repair using type-cap rows: row index of type ti is ti
    base_lhs = [0] * N
    for k in range(N):
        ti = var_type[k]
        base_lhs[k] = lhs[k] - Z[ti]
    newZtype = [Z[ti] for ti in range(len(types))]
    for k in range(N):
        ti = var_type[k]
        need = -D * model['c'][k] - base_lhs[k]
        if need > newZtype[ti]:
            newZtype[ti] = need
    for ti in range(len(types)):
        Z[ti] = int(newZtype[ti])
    # re-verify exact feasibility on every variable
    lhs = [0] * N
    for i, (d, ub) in enumerate(rows):
        Zi = Z[i]
        if Zi:
            for k, a in d.items():
                if a:
                    lhs[k] += Zi * int(a)
    for k in range(N):
        assert lhs[k] >= -D * model['c'][k], ('infeasible', k, lhs[k], -D * model['c'][k])
    cost_num = sum(Z[i] * int(rows[i][1]) for i in range(M))
    const = int(model['const'])
    sh = int(shift)
    lb_num = const * D - cost_num + sh * D
    if lb_num <= -D:
        return None
    y = [[i, -int(Z[i])] for i in range(M) if Z[i]]
    rec = dict(q=q, n=n, p=list(p), mode='free', D=int(D), y=y,
               lb=[int(lb_num), int(D)], dual_kind='lp_scaled_repair')
    return rec, lb_num, D


def one(p0):
    p = tuple(p0); q = Q; n = sum(p)
    t0 = time.time()
    cache = MF.profile_cache(p, q)
    model = MF.build_free(p, q, cache=cache)
    val, marg = solve_float_highs(model)
    if val is None:
        return dict(p=list(p), status='lp_failed', elapsed=time.time() - t0)
    shift = Phi(q, n) - Bfun(q, n)
    lplb = val + float(shift)
    if lplb <= -1.0:
        return dict(p=list(p), status='lp_insufficient', lplb=lplb, elapsed=time.time() - t0)
    zfloat = np.maximum(0.0, -np.asarray(marg, dtype=float))
    # if marginals have wrong sign / zeros, try all
    best = None
    for D in (10**8, 10**10, 10**12, 10**14):
        for mode in ('round', 'floor', 'ceil'):
            try:
                res = try_scale(model, zfloat, D, mode, shift)
            except AssertionError:
                continue
            if res is not None:
                rec, lb_num, DD = res
                lb = F(lb_num, DD)
                if best is None or lb > best[0]:
                    best = (lb, rec)
        if best is not None:
            break
    if best is None:
        return dict(p=list(p), status='repair_failed', lplb=lplb, elapsed=time.time() - t0)
    lb, rec = best
    return dict(p=list(p), status='certified', rec=rec, lb=str(lb),
                lplb=lplb, elapsed=time.time() - t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--list', required=True)
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--out', required=True)
    ap.add_argument('--progress', type=int, default=5)
    a = ap.parse_args()
    L = json.load(open(a.list))
    tasks = [tuple(x['p']) if isinstance(x, dict) else tuple(x) for x in L]
    t0 = time.time()
    out = open(a.out, 'a'); donef = a.out + '.done'
    doneset = set()
    if os.path.exists(donef):
        for l in open(donef):
            if l.strip():
                doneset.add(tuple(json.loads(l)))
    todo = [p for p in tasks if p not in doneset]
    print('tasks', len(tasks), 'done', len(doneset), 'todo', len(todo), flush=True)
    counts = {}
    with open(donef, 'a') as fd:
        with Pool(a.procs) as pool:
            for i, res in enumerate(pool.imap_unordered(one, todo, chunksize=1), 1):
                counts[res['status']] = counts.get(res['status'], 0) + 1
                p = tuple(res['p'])
                if res['status'] == 'certified':
                    out.write(json.dumps(res['rec'], separators=(',', ':')) + '\n')
                    out.flush()
                    fd.write(json.dumps(list(p)) + '\n'); fd.flush()
                with open(a.out + '.status', 'a') as fs:
                    fs.write(json.dumps({k: v for k, v in res.items() if k != 'rec'}) + '\n')
                if i % a.progress == 0:
                    print('progress %d/%d counts=%s last=%s elapsed=%.1f' % (
                        i, len(todo), counts, res['p'][:5], time.time() - t0), flush=True)
    out.close()
    print('DONE counts', counts, 'elapsed', time.time() - t0, flush=True)


if __name__ == '__main__':
    main()
