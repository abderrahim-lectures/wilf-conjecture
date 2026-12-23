#!/usr/bin/env python3
"""Checkpointed free-relaxation exact-dual generator for the 395 q=28 open
residual profiles.  Float LP (HiGHS) is only a discovery oracle; every record
is verified in exact integer/Fraction arithmetic on all N coordinates via
the independent model builder copied into ./verify_certs.py.
"""
import os, sys, json, time, argparse, math
from multiprocessing import Pool
from fractions import Fraction as F
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
for _p in [os.path.join(ROOT, '.ultramath/smxy1oera/m5'),
           os.path.join(ROOT, 'research/homology-resolutions-3'),
           os.path.join(ROOT, 'research/corrected-q1112'),
           os.path.join(ROOT, 'research/corrected-general-q10/q11_q12'),
           os.path.join(ROOT, '.ultramath/smxxmaj6f/m4/work/lib')]:
    sys.path.insert(0, _p)
import model_free as MF
import repair as RP
import numpy as np
from scipy.sparse import csr_matrix
import highspy

DENS = (10**2, 10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**12, 10**15)

def verify_free_allN(model, y, D):
    rows = model['rows']; N = model['N']; c = model['c']
    acc = [0] * N; dobj = 0; seen = set()
    for ri, num in y:
        if ri in seen or ri < 0 or ri >= len(rows):
            raise AssertionError(('bad row', ri))
        seen.add(ri)
        if num > 0:
            raise AssertionError(('positive dual', ri, num))
        if num:
            d, ub = rows[ri]
            dobj += num * ub
            for k, a in d.items():
                acc[k] += num * a
    for k in range(N):
        if acc[k] > D * c[k]:
            raise AssertionError(('infeasible', k, acc[k], D * c[k]))
    return F(model['const']) + F(dobj, D)

def solve_float_highs(model):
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
    if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
        return None, None
    sol = h.getSolution()
    return float(model['const']) + float(h.getObjectiveValue()), np.array(sol.row_dual)

def try_free_dual(model, marg, target, q, n):
    raw = [0.0 if abs(float(v)) < 1e-11 else float(v) for v in marg]
    if any(v > 1e-9 for v in raw):
        return None
    shift = MF.Phi(q, n) - MF.Bfun(q, n)
    for D0 in DENS:
        fracs = []; L = 1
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
            lb = verify_free_allN(model, y, L) + shift
            if lb > -1:
                return (L, y, lb)
        except AssertionError:
            pass
    return None

def work(args):
    idx, p = args
    q = 28; p = tuple(p); n = sum(p)
    t0 = time.time()
    out = dict(idx=idx, n=n, status=None, rec=None, lp_lb=None, N=None, rows=None, elapsed=None)
    try:
        shift = MF.Phi(q, n) - MF.Bfun(q, n)
        target = F(-1) - shift
        cache = MF.profile_cache(p, q)
        model = MF.build_free(p, q, cache=cache)
        out['N'] = model['N']; out['rows'] = len(model['rows'])
        if all(x >= 0 for x in model['c']):
            LB = F(model['const']) + shift
            if LB > -1:
                out['rec'] = dict(q=q, n=n, p=list(p), mode='free', D=1, y=[],
                                  lb=[int(LB.numerator), int(LB.denominator)])
                out['status'] = 'free_trivial'; out['elapsed'] = time.time() - t0
                return out
        val, marg = solve_float_highs(model)
        if val is None:
            out['status'] = 'lp_failed'; out['elapsed'] = time.time() - t0
            return out
        out['lp_lb'] = repr(val + float(shift))
        if val + float(shift) <= -1.0 - 1e-6:
            out['status'] = 'lp_insufficient'; out['elapsed'] = time.time() - t0
            return out
        # 1) direct rounding of float marginals (exact all-N verification)
        r = try_free_dual(model, marg, target, q, n)
        if r is not None:
            D, y, lb = r
            lb2 = verify_free_allN(model, y, D) + shift
            assert lb2 == lb and lb2 > -1
            out['rec'] = dict(q=q, n=n, p=list(p), mode='free', D=int(D), y=y,
                              lb=[int(lb2.numerator), int(lb2.denominator)])
            out['status'] = 'free_round'; out['elapsed'] = time.time() - t0
            return out
        # 2) exact greedy repair from rounded marginals
        r2 = RP.cert_from_marginals(model, marg, q, n, shift, target)
        if r2 is not None:
            D, y, LB = r2
            lb2 = verify_free_allN(model, y, D) + shift
            assert lb2 == LB and lb2 > -1
            out['rec'] = dict(q=q, n=n, p=list(p), mode='free', D=int(D), y=y,
                              lb=[int(lb2.numerator), int(lb2.denominator)])
            out['status'] = 'free_repair'; out['elapsed'] = time.time() - t0
            return out
        out['status'] = 'free_failed'; out['elapsed'] = time.time() - t0
        return out
    except Exception as e:
        out['status'] = 'exception:' + repr(e); out['elapsed'] = time.time() - t0
        return out

def read_done(path):
    done = set()
    if os.path.exists(path):
        for line in open(path):
            if line.strip():
                done.add(int(json.loads(line)))
    return done

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--open', default=os.path.join(ROOT, 'research/corrected-depth-6/depth28/q28_open_residual_v2.json'))
    ap.add_argument('--out', default=os.path.join(HERE, 'certs/free_records.jsonl'))
    ap.add_argument('--done', default=os.path.join(HERE, 'logs/free_done.jsonl'))
    ap.add_argument('--status', default=os.path.join(HERE, 'logs/free_status.jsonl'))
    ap.add_argument('--progress', type=int, default=5)
    a = ap.parse_args()
    L = json.load(open(a.open))
    tasks = list(enumerate(L))
    doneset = read_done(a.done)
    # also consider pass1 output as done? No: it was written by older script;
    # we re-run everything not in pass2 done (pass1 records already exist but
    # re-certifying is cheap for most and guarantees one canonical file).
    todo = [t for t in tasks if t[0] not in doneset]
    if a.limit:
        todo = todo[:a.limit]
    print('pass2 tasks total=%d done=%d todo=%d procs=%d' % (len(tasks), len(doneset), len(todo), a.procs), flush=True)
    t0 = time.time(); nok = 0; nfail = 0
    fout = open(a.out, 'a'); fdone = open(a.done, 'a'); fst = open(a.status, 'a')
    with Pool(a.procs) as pool:
        for k, res in enumerate(pool.imap_unordered(work, todo, chunksize=1), 1):
            st = dict(idx=res['idx'], n=res['n'], status=res['status'], lp_lb=res['lp_lb'],
                      N=res['N'], rows=res['rows'], elapsed=res['elapsed'])
            fst.write(json.dumps(st) + '\n'); fst.flush()
            if res['rec'] is not None:
                fout.write(json.dumps(res['rec'], separators=(',', ':')) + '\n'); fout.flush()
                fdone.write(json.dumps(res['idx']) + '\n'); fdone.flush()
                nok += 1
            else:
                nfail += 1
            if k % a.progress == 0 or res['status'] not in ('free_round', 'free_repair'):
                print('progress %d/%d idx=%d status=%s N=%s lp_lb=%s t=%.1f tot=%.1f ok=%d fail=%d' % (
                    k, len(todo), res['idx'], res['status'], res['N'],
                    (res['lp_lb'] or '')[:14], res['elapsed'] or 0, time.time() - t0, nok, nfail), flush=True)
    fout.close(); fdone.close(); fst.close()
    print('PASS2_DONE todo=%d ok=%d fail=%d elapsed=%.1f' % (len(todo), nok, nfail, time.time() - t0), flush=True)

if __name__ == '__main__':
    main()
