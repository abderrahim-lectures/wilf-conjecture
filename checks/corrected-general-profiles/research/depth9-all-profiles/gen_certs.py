#!/usr/bin/env python3
"""Generate exact rational dual certificates for q=9 all-profile depth bound.
Uses scipy LP oracle for discovery only; every saved dual is re-verified exactly.
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import models
import exact_dual

DENS = (10**2, 10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**12, 10**15)

def model_bounds(model):
    if 'free' in model:
        free = model['free']; nx = model['n_x']
        out = []
        for k in range(model['N']):
            if k in free: out.append((None, None))
            elif k < nx: out.append((0, 1))
            else: out.append((0, None))
        return out
    return [(0, None)] * model['N']

def solve_float(model):
    rows = model['rows']; N = model['N']; M = len(rows)
    if N == 0:
        return float(model['const']), np.zeros(M)
    import highspy
    data = []; ri = []; ci = []; ub = np.zeros(M)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            if v != 0:
                ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(M, N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    bnds = model_bounds(model)
    lbv = np.array([-1e30 if l is None else float(l) for l, u in bnds])
    ubv = np.array([1e30 if u is None else float(u) for l, u in bnds])
    lp = highspy.HighsLp()
    lp.num_col_ = N; lp.num_row_ = M
    lp.col_cost_ = c; lp.col_lower_ = lbv; lp.col_upper_ = ubv
    lp.row_lower_ = np.full(M, -1e30); lp.row_upper_ = ub
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32)
    lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.passModel(lp); h.run()
    try:
        sol = h.getSolution()
        val = h.getObjectiveValue()
        marg = np.array(sol.row_dual)
    except Exception:
        return None, None
    return float(model['const']) + float(val), marg

def rationalize(model, marg):
    M = len(model['rows'])
    raw = [0.0 if abs(float(v)) < 1e-11 else float(v) for v in marg]
    last_err = None
    for D in DENS:
        y = []
        for i, v in enumerate(raw):
            if v == 0.0:
                continue
            if v > 1e-9:
                y = None; break
            q = F(v).limit_denominator(D)
            if q > 0: q = F(0)
            if q != 0:
                y.append([i, int(q.numerator), int(q.denominator)])
        if y is None: continue
        try:
            lb = models.verify_dual(model, [(i, n, d) for i, n, d in y], F(-1))
            return y, lb
        except AssertionError as e:
            last_err = e
            continue
    return None, None

def make_record(p, lam, mu, op, y, lb):
    return dict(n=sum(p), p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                y=y, lb=[int(lb.numerator), int(lb.denominator)])

def work_profile(args):
    n, p, cells, kind = args
    out = []; fails = []
    cache = models.profile_cache(p) if kind in ('base','linear') else None
    for lam, mu, op in cells:
        if kind == 'base':
            m = models.base_model(p, lam, mu, op, with_C=False, cache=cache)
        elif kind == 'linear':
            m = models.build_linear_model(p, lam, mu, op, cache=cache)
        elif kind == 'moment':
            m = models.build_moment_model(p, lam, mu, op)
        elif kind == 'activity':
            m = models.build_activity_model(p[0]-1, p[1], lam, mu, op)
        else:
            raise ValueError(kind)
        if kind == 'activity':
            try:
                y, lb = exact_dual.exact_basis_cert(m, model_bounds(m))
            except Exception as e:
                fails.append((n, p, str(lam), str(mu), bool(op), 'basis_fail', str(e))); continue
            out.append(make_record(p, lam, mu, op, y, lb)); continue
        val, marg = solve_float(m)
        y, lb = (None, None)
        if marg is not None:
            y, lb = rationalize(m, marg)
        if y is None:
            try:
                y, lb = exact_dual.exact_basis_cert(m, model_bounds(m))
            except Exception as e:
                fails.append((n, p, str(lam), str(mu), bool(op), 'fail', str(e))); continue
        out.append(make_record(p, lam, mu, op, y, lb))
    return (n, p, out, fails)

def residual_sets():
    non = json.load(open(os.path.join(HERE, 'residual51.json')))
    bad4_profiles = {(2,1,0,0,0,0,0),(3,1,0,0,0,0,0),(4,1,0,0,0,0,0),(5,1,0,0,0,0,0)}
    activity = [r for r in non if tuple(r['p']) in bad4_profiles and r['lam'] == '0' and r['mu'] == '1/8' and r['op']]
    moment = [r for r in non if not (tuple(r['p']) in bad4_profiles and r['lam'] == '0' and r['mu'] == '1/8' and r['op'])]
    return moment, activity

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--kind', choices=['base', 'linear', 'moment', 'activity'], required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=3)
    args = ap.parse_args()
    cells = models.cell_list()
    explicit = None
    if args.kind in ('moment', 'activity'):
        moment, activity = residual_sets()
        lst = moment if args.kind == 'moment' else activity
        pargs = []
        for r in lst:
            p = tuple(r['p']); lam = F(r['lam']); mu = F(r['mu']); op = bool(r['op'])
            pargs.append((sum(p), p, [(lam, mu, op)], args.kind))
    else:
        res51 = set()
        for r in json.load(open(os.path.join(HERE, 'residual51.json'))):
            res51.add((tuple(r['p']), r['lam'], r['mu'], bool(r['op'])))
        bad229 = set()
        for r in json.load(open(os.path.join(HERE, '..', '..', '.ultramath/smxw5r45s/m1/certs/q9_scan_conflict.json')))['bad']:
            bad229.add((tuple(r['p']), r['lam'], r['mu'], bool(r['op'])))
        pargs = []
        for n in range(3, 10):
            for p in models.profiles(n):
                if all(x == 0 for x in p[1:]):
                    continue
                use_cells = []
                for c in cells:
                    key = (tuple(p), str(c[0]), str(c[1]), c[2])
                    if args.kind == 'base':
                        if key in bad229: continue
                    else:  # linear Model A on bad non-residual
                        if key not in bad229 or key in res51: continue
                    use_cells.append(c)
                if use_cells:
                    pargs.append((n, p, use_cells, args.kind))
    t0 = time.time(); ncert = 0; allfails = []; nprof = 0
    with gzip.open(args.out, 'wt') as fout:
        with Pool(args.procs) as pool:
            for n, p, out, fails in pool.imap_unordered(work_profile, pargs, chunksize=1):
                nprof += 1
                for rec in out:
                    fout.write(json.dumps(rec, separators=(',', ':')) + '\n'); ncert += 1
                allfails.extend(fails)
                if nprof % 50 == 0:
                    print(f'{args.kind}: profiles {nprof}/{len(pargs)} certs {ncert} fails {len(allfails)} elapsed {time.time()-t0:.1f}s', flush=True)
    print('DONE', args.kind, 'profiles', nprof, 'certs', ncert, 'fails', len(allfails), 'time', round(time.time()-t0, 1), flush=True)
    if allfails:
        json.dump(allfails, open(args.out + '.fails.json', 'w'))
        print('FAILS sample', allfails[:10])

if __name__ == '__main__':
    main()
