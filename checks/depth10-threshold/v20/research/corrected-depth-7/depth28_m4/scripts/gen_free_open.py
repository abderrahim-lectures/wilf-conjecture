#!/usr/bin/env python3
"""Exact cell-free dual certificate generator for the 395 q=28 open profiles.

Float LP is used only as an oracle.  Every emitted record is checked by the
independent exact verifier lib/verify_certs.py (Fraction/integer arithmetic)
before being written.  Resumable: existing records in --out are loaded and
their profiles skipped.

Usage:
  python3 gen_free_open.py --out ../certs/q28_open_free.jsonl [--limit N] [--procs 2]
"""
import os, sys, json, time, argparse, math
from fractions import Fraction as F
from math import gcd
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
MDIR = os.path.abspath(os.path.join(HERE, '..'))
ROOT = os.path.abspath(os.path.join(MDIR, '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(MDIR, 'lib'))
import model_free as MF
import models_Q as MQ
import m1_gen_certs as G
import verify_certs as V
from exact_basis import exact_basis_cert

Q = 28
OPEN = os.path.join(ROOT, 'research/corrected-depth-6/depth28/q28_open_residual_v2.json')


def convert_common(y):
    """Convert [[row,num,den],...] to common-denominator [[row,num],...],D."""
    L = 1
    for ri, num, den in y:
        L = L * den // gcd(L, den)
    yy = []
    g = L
    for ri, num, den in y:
        v = num * (L // den)
        if v != 0:
            yy.append([int(ri), int(v)])
            g = gcd(g, abs(v))
    D = L // g
    yy = [[ri, v // g] for ri, v in yy]
    return yy, int(D)


def make_rec(p, n, D, y, lb):
    return dict(q=Q, n=n, p=list(p), mode='free', D=int(D), y=y,
                lb=[int(lb.numerator), int(lb.denominator)])


def marginal_repair(model, marg, target, shift, p, n, maxit=20000):
    """Fast exact repair of rationalised simplex marginals (y=-z<=0).

    All arithmetic used for the acceptance decision is exact integer/Fraction;
    the float marginal is only a starting point.
    """
    rows = model['rows']; N = model['N']; c = model['c']; const = F(model['const'])
    ubf = [int(u) if isinstance(u, int) else F(u) for d, u in rows]
    zf = [0.0 if abs(float(v)) < 1e-12 else max(0.0, -float(v)) for v in marg]
    posrows = [[] for _ in range(N)]
    for i, (d, u) in enumerate(rows):
        for k, a in d.items():
            if a > 0:
                posrows[k].append((i, int(a)))
    for D in (10**6, 10**8, 10**10, 10**12, 10**15):
        numz = [int(round(v * D)) if v > 0 else 0 for v in zf]
        # integer slack = D*c + A^T numz (need >= 0 for all k)
        slack = [D * int(ck) for ck in c]
        obj = 0  # sum numz_i * ub_i
        for i, zi in enumerate(numz):
            if zi:
                d, u = rows[i]
                obj += zi * int(ubf[i])
                for k, a in d.items():
                    slack[k] += zi * int(a)
        ok_repair = True
        import heapq
        heap = [(slack[k], k) for k in range(N) if slack[k] < 0]
        heapq.heapify(heap)
        it = 0
        while heap:
            s, k = heapq.heappop(heap)
            if s != slack[k] or s >= 0:
                continue
            cand = posrows[k]
            if not cand:
                ok_repair = False
                break
            best = None
            for i, a in cand:
                delta = (-s + a - 1) // a
                cost = delta * int(ubf[i])
                if best is None or cost < best[0]:
                    best = (cost, i, delta, a)
            _, i, delta, a = best
            numz[i] += delta
            obj += delta * int(ubf[i])
            for kk, aa in rows[i][0].items():
                slack[kk] += delta * int(aa)
                if slack[kk] < 0:
                    heapq.heappush(heap, (slack[kk], kk))
            it += 1
            if it > maxit:
                ok_repair = False
                break
        if not ok_repair:
            continue
        if min(slack) < 0:
            continue
        y = [[i, -zi] for i, zi in enumerate(numz) if zi != 0]
        lb0 = F(const) - F(obj, D)
        lb = lb0 + shift
        if lb <= -1:
            continue
        rec = make_rec(p, n, D, y, lb)
        try:
            V.check_free(rec, Q)
        except AssertionError:
            continue
        return rec
    return None


def solve_float_fast(model):
    """Float LP oracle (HiGHS simplex). Never used for any assertion."""
    import numpy as np
    import highspy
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
    h.setOptionValue('solver', 'simplex')
    h.passModel(lp); h.run()
    try:
        sol = h.getSolution()
        val = float(model['const']) + float(h.getObjectiveValue())
        marg = np.array(sol.row_dual)
    except Exception:
        return None, None
    status = h.getModelStatus()
    if status not in (highspy.HighsModelStatus.kOptimal,):
        return None, None
    return val, marg


def one(task):
    idx, p = task
    p = tuple(p)
    n = sum(p)
    t0 = time.time()
    try:
        cache = MF.profile_cache(p, Q)
        model = MF.build_free(p, Q, cache)
        shift = F(MF.Phi(Q, n) - MF.Bfun(Q, n))
        target = F(-1) - shift
        # trivial nonnegative cost
        if all(x >= 0 for x in model['c']):
            lb = F(model['const']) + shift
            if lb > -1:
                rec = make_rec(p, n, 1, [], lb)
                V.check_free(rec, Q)
                return dict(i=idx, n=n, p=list(p), kind='nonneg', rec=rec,
                            dt=time.time()-t0, N=model['N'], nrows=len(model['rows']))
        val, marg = solve_float_fast(model)
        if val is None:
            return dict(i=idx, n=n, p=list(p), kind='inf', dt=time.time()-t0,
                        N=model['N'], nrows=len(model['rows']))
        margin = val - float(target)
        if val > float(target):
            # 1. direct rational rounding of HiGHS marginals
            res = G.try_free_dual(model, marg, target, Q, n)
            if res is not None:
                D, y, lb = res
                rec = make_rec(p, n, D, y, lb)
                try:
                    V.check_free(rec, Q)
                    return dict(i=idx, n=n, p=list(p), kind='round', rec=rec,
                                dt=time.time()-t0, N=model['N'], nrows=len(model['rows']),
                                margin=margin)
                except AssertionError:
                    pass
            # 2. exact greedy repair of rationalised marginals (fast)
            try:
                rec = marginal_repair(model, marg, target, shift, p, n)
                if rec is not None:
                    return dict(i=idx, n=n, p=list(p), kind='mrep', rec=rec,
                                dt=time.time()-t0, N=model['N'], nrows=len(model['rows']),
                                margin=margin)
            except Exception:
                pass
            # 3. exact simplex basis over Q (only for moderate model sizes)
            basis_err = 'skipped-large'
            if model['N'] <= 6000 and len(model['rows']) <= 2000:
                try:
                    def vd(mo, yy, tg):
                        L = 1
                        for ri, num, den in yy:
                            L = L * den // gcd(L, den)
                        y2 = []
                        for ri, num, den in yy:
                            v = num * (L // den)
                            if v != 0:
                                y2.append([int(ri), int(v)])
                        lb0 = G.verify_free_dual(mo, y2, L)
                        if lb0 <= tg:
                            raise AssertionError(('bound', lb0, tg))
                        return lb0
                    y3, lb0 = exact_basis_cert(model, vd, target)
                    yy, D = convert_common(y3)
                    lb0b = G.verify_free_dual(model, yy, D)
                    lb = lb0b + shift
                    if lb <= -1:
                        raise AssertionError(('final bound', lb))
                    rec = make_rec(p, n, D, yy, lb)
                    V.check_free(rec, Q)
                    return dict(i=idx, n=n, p=list(p), kind='basis', rec=rec,
                                dt=time.time()-t0, N=model['N'], nrows=len(model['rows']),
                                margin=margin)
                except Exception as e:
                    basis_err = repr(e)
            # 4. IPM dual repair fallback
            try:
                rec = dual_repair_free_local(model, target, p, n, shift)
                if rec is not None:
                    V.check_free(rec, Q)
                    return dict(i=idx, n=n, p=list(p), kind='repair', rec=rec,
                                dt=time.time()-t0, N=model['N'], nrows=len(model['rows']),
                                margin=margin)
            except Exception as e:
                repair_err = repr(e)
            else:
                repair_err = 'none'
            return dict(i=idx, n=n, p=list(p), kind='exact_fail', dt=time.time()-t0,
                        N=model['N'], nrows=len(model['rows']), margin=margin,
                        basis_err=basis_err, repair_err=repair_err)
        return dict(i=idx, n=n, p=list(p), kind='hard', dt=time.time()-t0,
                    N=model['N'], nrows=len(model['rows']), margin=margin,
                    val=val, target=float(target))
    except Exception as e:
        return dict(i=idx, n=n, p=list(p), kind='error', err=repr(e), dt=time.time()-t0)


def dual_repair_free_local(model, target, p, n, shift):
    """Free-model IPM dual rationalisation + greedy exact repair (copied from gen_q)."""
    import numpy as np
    from scipy.sparse import csr_matrix
    import scipy.optimize as opt
    rows = model['rows']; N = model['N']; M = len(rows)
    c = model['c']; const = F(model['const'])
    ubf = [F(u) for d, u in rows]
    data = []; ri = []; ci = []; ub = np.zeros(M)
    for i, (d, u) in enumerate(rows):
        for k, a in d.items():
            ri.append(i); ci.append(k); data.append(float(a))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(M, N))
    cvec = np.array([float(x) for x in c])
    try:
        r = opt.linprog(ub, A_ub=-A.T.tocsr(), b_ub=cvec, bounds=[(0, None)] * M,
                        method='highs-ipm')
    except Exception:
        return None
    if not r.success or r.x is None:
        return None
    zf = r.x
    posrows = [[] for _ in range(N)]
    for i, (d, u) in enumerate(rows):
        for k, a in d.items():
            if a > 0:
                posrows[k].append((i, a))
    for Dr in (10**6, 10**8, 10**10, 10**12):
        zrat = [F(0)] * M
        for i, vv in enumerate(zf):
            if vv > 1e-12:
                fv = F(float(vv)).limit_denominator(Dr)
                if fv > 0:
                    zrat[i] = fv
        slack = [F(x) for x in c]
        obj = F(0)
        for i, zi in enumerate(zrat):
            if zi == 0:
                continue
            obj += zi * ubf[i]
            for k, a in rows[i][0].items():
                slack[k] += zi * F(a)
        for it in range(5000):
            bad = [k for k in range(N) if slack[k] < 0]
            if not bad:
                break
            k = min(bad, key=lambda kk: slack[kk])
            if not posrows[k]:
                break
            best = None
            for i, a in posrows[k]:
                delta = (-slack[k]) / F(a)
                cost = delta * ubf[i]
                if best is None or cost < best[0]:
                    best = (cost, i, delta)
            _, i, delta = best
            zrat[i] += delta
            for kk, aa in rows[i][0].items():
                slack[kk] += delta * F(aa)
            obj += delta * ubf[i]
        if any(s < 0 for s in slack):
            continue
        if const - obj <= target:
            continue
        # common denominator form
        y3 = []
        for i, zi in enumerate(zrat):
            if zi != 0:
                f = -zi
                y3.append([i, int(f.numerator), int(f.denominator)])
        yy, D = convert_common(y3)
        try:
            lb0 = G.verify_free_dual(model, yy, D)
        except AssertionError:
            continue
        lb = lb0 + shift
        if lb > -1:
            return make_rec(p, n, D, yy, lb)
    return None


def load_done(path):
    done = set()
    if os.path.exists(path):
        for l in open(path):
            if not l.strip():
                continue
            try:
                r = json.loads(l)
            except Exception:
                continue
            if r.get('mode') == 'free':
                done.add(tuple(r['p']))
    return done


def sanitize_tail(path):
    if not os.path.exists(path):
        return
    data = open(path, 'rb').read()
    if not data:
        return
    if not data.endswith(b'\n'):
        cut = data.rfind(b'\n') + 1
        with open(path, 'r+b') as f:
            f.truncate(cut)
        print('truncated partial trailing line to', cut, flush=True)
    # also drop any unparsable complete lines at end (defensive)
    while True:
        lines = open(path, 'rb').read().splitlines(keepends=True)
        if not lines:
            break
        try:
            json.loads(lines[-1])
            break
        except Exception:
            with open(path, 'r+b') as f:
                f.truncate(len(b''.join(lines[:-1])))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--procs', type=int, default=2)
    a = ap.parse_args()
    sanitize_tail(a.out)
    profs = [tuple(p) for p in json.load(open(OPEN))]
    done = load_done(a.out)
    tasks = [(i, p) for i, p in enumerate(profs) if p not in done]
    if a.limit:
        tasks = tasks[:a.limit]
    print('open=%d done=%d todo=%d' % (len(profs), len(done), len(tasks)), flush=True)
    t0 = time.time()
    stats = {}
    with open(a.out, 'a') as fo, Pool(a.procs) as pool:
        for k, res in enumerate(pool.imap_unordered(one, tasks, chunksize=1), 1):
            kind = res['kind']; stats[kind] = stats.get(kind, 0) + 1
            if 'rec' in res:
                fo.write(json.dumps(res['rec'], separators=(',', ':')) + '\n'); fo.flush()
            else:
                print('NONCERT', json.dumps({kk: vv for kk, vv in res.items() if kk != 'rec'}, separators=(',', ':')), flush=True)
            if k % 10 == 0 or k == len(tasks):
                print(k, '/', len(tasks), stats, 'elapsed %.1f' % (time.time()-t0), flush=True)
    print('GEN_DONE', stats, 'elapsed %.1f' % (time.time()-t0), flush=True)


if __name__ == '__main__':
    main()
