#!/usr/bin/env python3
"""Exact 460-cell dual certificates for the single q=28 hard profile
p=(1,9,0^24), n=10, whose cell-free LP bound is -90 <= -1.

Each cell record is checked by the independent exact verifier
lib/verify_certs.py (Fraction arithmetic) before being written.
"""
import os, sys, json, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
MDIR = os.path.abspath(os.path.join(HERE, '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(MDIR, 'lib'))
import models_Q as MQ
import model_free as MF
import m1_gen_certs as G
import verify_certs as V
from exact_basis import exact_basis_cert

Q = 28
P_HARD = tuple([1, 9] + [0] * 24)
N_HARD = 10


def one_cell(task):
    idx, lam, mu, op = task
    t0 = time.time()
    p = P_HARD; n = N_HARD
    try:
        cache = MQ.profile_cache(p, Q)
        cm = MQ.base_model(p, lam, mu, op, Q, cache=cache)
        shift = F(MF.Phi(Q, n) - MF.Bfun(Q, n))
        target = F(-1) - shift
        y = None; lb = None; kind = None
        if all(x >= 0 for x in cm['c']):
            lb0 = F(cm['const'])
            if lb0 + shift > -1:
                y = []; lb = lb0; kind = 'nonneg'
        if y is None:
            val, mg = MQ.solve_float(cm)
            if val is None:
                return dict(idx=idx, lam=str(lam), mu=str(mu), op=int(op), kind='inf', dt=time.time()-t0)
            if mg is not None:
                res = G.try_cell_dual(cm, mg, target)
                if res is not None:
                    y, lb = res; kind = 'round'
        if y is None:
            try:
                def _vdual(mo, yy, tg):
                    lbv = G.verify_cell_dual(mo, yy)
                    if lbv <= tg:
                        raise AssertionError(('bound', lbv, tg))
                    return lbv
                y, lb = exact_basis_cert(cm, _vdual, target)
                kind = 'basis'
            except Exception as e:
                basis_err = repr(e)
                try:
                    res = G.dual_repair_cell(cm, target)
                except Exception as e2:
                    res = None
                    repair_err = repr(e2)
                else:
                    repair_err = 'none'
                if res is None:
                    return dict(idx=idx, lam=str(lam), mu=str(mu), op=int(op), kind='fail',
                                basis_err=basis_err, repair_err=repair_err, dt=time.time()-t0)
                y, lb = res; kind = 'repair'
        lbB = lb + shift
        rec = dict(q=Q, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu), op=int(op),
                   y=y, lb=[int(lbB.numerator), int(lbB.denominator)])
        V.check_cell(rec, Q)
        return dict(idx=idx, lam=str(lam), mu=str(mu), op=int(op), kind=kind, rec=rec,
                    dt=time.time()-t0)
    except Exception as e:
        return dict(idx=idx, lam=str(lam), mu=str(mu), op=int(op), kind='error', err=repr(e), dt=time.time()-t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=2)
    a = ap.parse_args()
    cells = MQ.cell_list(Q)
    assert len(cells) == 460
    done = set()
    if os.path.exists(a.out):
        for l in open(a.out):
            if l.strip():
                r = json.loads(l)
                done.add((tuple(r['p']), r['lam'], r['mu'], r['op']))
    tasks = []
    for idx, (lam, mu, op) in enumerate(cells):
        if (P_HARD, str(lam), str(mu), int(op)) in done:
            continue
        tasks.append((idx, lam, mu, op))
    print('cells', len(cells), 'done', len(done), 'todo', len(tasks), flush=True)
    t0 = time.time(); stats = {}
    with open(a.out, 'a') as fo, Pool(a.procs) as pool:
        for k, res in enumerate(pool.imap_unordered(one_cell, tasks, chunksize=1), 1):
            stats[res['kind']] = stats.get(res['kind'], 0) + 1
            if 'rec' in res:
                fo.write(json.dumps(res['rec'], separators=(',', ':')) + '\n'); fo.flush()
            else:
                print('NONCERT', json.dumps(res, separators=(',', ':')), flush=True)
            if k % 25 == 0 or k == len(tasks):
                print(k, '/', len(tasks), stats, 'elapsed %.1f' % (time.time()-t0), flush=True)
    print('CELLS_DONE', stats, 'elapsed %.1f' % (time.time()-t0), flush=True)


if __name__ == '__main__':
    main()
