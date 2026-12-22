#!/usr/bin/env python3
"""Generate exact rational dual certificates for the residual q=11,12 base cases.

For each profile p=(p_1,...,p_{q-2}) with p_1>=1, sum p_j=n (p_{q-1}=0):
  * try the cell-free relaxation (model_free.build_free); if its exact dual
    bound L_0 + Phi_q(n) - B_q(n) > -1, store one record (mode="free");
  * otherwise (or if rationalisation fails) solve all Farey cells with the
    base cell model (models_Q.base_model) and store one record per cell.
Every stored dual is verified exactly (common-denominator integer arithmetic
for free records; Fraction arithmetic for cell records) before writing.

Float LP is used only as a discovery oracle (SciPy HiGHS).
"""
import sys, os, json, gzip, time, argparse, math
from fractions import Fraction as F
from math import comb, gcd
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import model_free as MF
sys.path.insert(0, os.path.join(HERE, '..', 'corrected-general-q10', 'q11_q12'))
import models_Q as MQ
from exact_basis import exact_basis_cert
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

DENS = (10**2, 10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**12, 10**15)

def solve_float_rows(rows, cvec, const):
    N = len(cvec); MM = len(rows)
    if N == 0:
        return float(const), np.zeros(MM)
    data = []; ri = []; ci = []; ub = np.zeros(MM)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(MM, N))
    c = np.array([float(x) for x in cvec])
    res = linprog(c, A_ub=A, b_ub=ub, bounds=[(0, None)] * N, method='highs')
    if not res.success:
        return None, None
    return float(const) + res.fun, res.ineqlin.marginals

def verify_free_dual(model, y, D):
    """y = list [ri, num] with dual yi=num/D <= 0. Returns exact L_B (Fraction)."""
    rows = model['rows']; N = model['N']
    acc = {}
    dobj = 0
    seen = set()
    for ri, num in y:
        if ri in seen or ri < 0 or ri >= len(rows):
            raise AssertionError(('bad row', ri))
        seen.add(ri)
        if num > 0:
            raise AssertionError(('positive dual', ri, num))
        if num == 0:
            continue
        d, ub = rows[ri]
        dobj += num * ub
        for k, a in d.items():
            acc[k] = acc.get(k, 0) + num * a
    for k, v in acc.items():
        if v > D * model['c'][k]:
            raise AssertionError(('infeasible', k, v, D * model['c'][k]))
    # D*const + dobj > D*target ; here return exact lower bound on L_0 (not shifted)
    return F(model['const']) + F(dobj, D)

def free_LB(model, y, D, q, n):
    L0 = verify_free_dual(model, y, D)
    return L0 + MF.Phi(q, n) - MF.Bfun(q, n)

def try_free_dual(model, marg, target, q, n):
    """Try to rationalise float marginals into an exact free dual with LB > -1."""
    raw = [0.0 if abs(float(v)) < 1e-11 else float(v) for v in marg]
    if any(v > 1e-9 for v in raw):
        return None
    # Strategy 1: per-entry limit_denominator, common denominator lcm
    for D0 in DENS:
        fracs = []
        L = 1
        for i, v in enumerate(raw):
            if v == 0.0:
                continue
            fv = F(v).limit_denominator(D0)
            if fv > 0:
                fv = F(0)
            if fv != 0:
                fracs.append((i, fv))
                L = L * fv.denominator // gcd(L, fv.denominator)
        if L > 10**40:
            continue
        y = [[i, int(fv * L)] for i, fv in fracs]
        try:
            lb = free_LB(model, y, L, q, n)
            if lb > -1:
                return (L, y, lb)
        except AssertionError:
            pass
    # Strategy 2: direct uniform scaling D and round/floor
    for D in (10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**12):
        for mode in (0, 1, -1):
            y = []
            for i, v in enumerate(raw):
                if v == 0.0:
                    continue
                x = v * D
                if mode == 0:
                    num = int(round(x))
                elif mode == 1:
                    num = int(math.floor(x))
                else:
                    num = int(math.ceil(x))
                if num > 0:
                    num = 0
                if num != 0:
                    y.append([i, num])
            try:
                lb = free_LB(model, y, D, q, n)
                if lb > -1:
                    return (D, y, lb)
            except AssertionError:
                pass
    return None

# ----- cell model (Fraction) -----
def cell_model(p, lam, mu, op, q, cache=None):
    return MQ.base_model(p, lam, mu, op, q, cache=cache)

def verify_cell_dual(model, y):
    rows = model['rows']; N = model['N']
    acc = {}; dobj = F(0); seen = set()
    for ri, num, den in y:
        if ri in seen or ri < 0 or ri >= len(rows):
            raise AssertionError(('bad row', ri))
        seen.add(ri)
        yi = F(num, den)
        if yi > 0:
            raise AssertionError(('pos dual', ri))
        d, ub = rows[ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    for k, v in acc.items():
        if v > model['c'][k]:
            raise AssertionError(('infeasible', k, v, model['c'][k]))
    return model['const'] + dobj

def try_cell_dual(model, marg, target):
    raw = [0.0 if abs(float(v)) < 1e-11 else float(v) for v in marg]
    if any(v > 1e-9 for v in raw):
        return None
    for D in DENS:
        y = []
        for i, v in enumerate(raw):
            if v == 0.0:
                continue
            qv = F(v).limit_denominator(D)
            if qv > 0:
                qv = F(0)
            if qv != 0:
                y.append([i, int(qv.numerator), int(qv.denominator)])
        try:
            lb = verify_cell_dual(model, y)
            if lb > target:
                return y, lb
        except AssertionError:
            pass
    return None

def work_profile(args):
    q, n, p = args
    shift = MF.Phi(q, n) - MF.Bfun(q, n)
    target = F(-1) - shift  # target for L_0 (free) / L_phi (cell)
    cache = MF.profile_cache(p, q)
    model = MF.build_free(p, q, cache=cache)
    val, marg = solve_float_rows(model['rows'], model['c'], model['const'])
    out = []
    if val is not None:
        res = try_free_dual(model, marg, target, q, n)
        if res is not None:
            D, y, lb = res
            out.append(dict(q=q, n=n, p=list(p), mode='free', D=int(D), y=y,
                            lb=[int(lb.numerator), int(lb.denominator)]))
            return out, []
    # fallback: cell-wise (also handles negative free LP profiles)
    # build cell cache in models_Q format
    qcache = MQ.profile_cache(p, q)
    bad = []
    cells = MQ.cell_list(q)
    for (lam, mu, op) in cells:
        cm = MQ.base_model(p, lam, mu, op, q, cache=qcache)
        v, mg = MQ.solve_float(cm)
        y = None; lb = None
        if mg is not None:
            y, lb = try_cell_dual(cm, mg, target)
        if y is None:
            try:
                def _vdual(mo, yy, tg):
                    lbv = verify_cell_dual(mo, yy)
                    if lbv <= tg:
                        raise AssertionError(('bound', lbv, tg))
                    return lbv
                y, lb = exact_basis_cert(cm, _vdual, target)
            except Exception as e:
                bad.append(dict(q=q, n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op), err=str(e)))
                continue
        lbB = lb + shift
        out.append(dict(q=q, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu),
                        op=int(op), y=y, lb=[int(lbB.numerator), int(lbB.denominator)]))
    return out, bad

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--nlo', type=int, required=True)
    ap.add_argument('--nhi', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=3)
    ap.add_argument('--bad', default=None)
    ap.add_argument('--limit', type=int, default=0)
    a = ap.parse_args()
    tasks = []
    for n in range(a.nlo, a.nhi + 1):
        for p in MF.profiles(n, a.q):
            tasks.append((a.q, n, p))
            if a.limit and len(tasks) >= a.limit:
                break
        if a.limit and len(tasks) >= a.limit:
            break
    t0 = time.time(); ncert = 0; badall = []; done = 0; modes = {'free': 0, 'cell': 0}
    with gzip.open(a.out, 'wt') as fout, Pool(a.procs) as pool:
        for out, bad in pool.imap(work_profile, tasks, chunksize=4):
            done += 1
            for rec in out:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n')
                ncert += 1
                modes[rec['mode']] += 1
            badall.extend(bad)
            if bad:
                print('BAD', bad[:2], flush=True)
            if done % 500 == 0 or done == len(tasks):
                print('q=%d n=%d..%d profiles %d/%d certs %d modes %s bad %d elapsed %.1fs' % (
                    a.q, a.nlo, a.nhi, done, len(tasks), ncert, modes, len(badall), time.time() - t0), flush=True)
    print('DONE q=%d profiles %d certs %d modes %s bad %d time %.1f' % (
        a.q, done, ncert, modes, len(badall), time.time() - t0), flush=True)
    if a.bad:
        json.dump(badall, open(a.bad, 'w'))

if __name__ == '__main__':
    main()
