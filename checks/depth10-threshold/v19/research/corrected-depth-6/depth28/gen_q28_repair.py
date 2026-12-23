#!/usr/bin/env python3
"""Fast free-certificate generator for remaining q28 profiles:
build free model, solve float LP; if optimum > target try try_free_dual then
dual_repair_free (HiGHS IPM dual + exact rational repair); emit exact free
record; otherwise classify hard (optimum <= target)."""
import os, sys, json, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, '.ultramath/smxy1oera/m5'))
import gen_q as Q, m1_gen_certs as G, model_free as MF

def one(task):
    q, n, p = task
    t0 = time.time()
    try:
        shift = F(MF.Phi(q, n) - MF.Bfun(q, n)); target = F(-1) - shift
        model = MF.build_free(p, q, cache=MF.profile_cache(p, q))
        if all(x >= 0 for x in model['c']):
            LB = F(model['const']) + shift
            if LB > -1:
                rec = dict(q=q, n=n, p=list(p), mode='free', D=1, y=[],
                           lb=[int(LB.numerator), int(LB.denominator)])
                return task, 'easy', rec, None, time.time()-t0
        val, marg = G.solve_float_rows(model['rows'], model['c'], model['const'])
        if val is None:
            return task, 'inf', None, None, time.time()-t0
        margin = val - float(target)
        if val > float(target):
            res = G.try_free_dual(model, marg, target, q, n)
            if res is not None:
                D, y, lb = res
                rec = dict(q=q, n=n, p=list(p), mode='free', D=int(D), y=y,
                           lb=[int(lb.numerator), int(lb.denominator)])
                return task, 'easy', rec, margin, time.time()-t0
            rec = Q.dual_repair_free(model, target)
            if rec is not None:
                return task, 'repair', rec, margin, time.time()-t0
            return task, 'exact', None, margin, time.time()-t0
        return task, 'hard', None, margin, time.time()-t0
    except Exception as e:
        return task, 'erro', None, repr(e), time.time()-t0

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--list', required=True)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--outprefix', default='q28_repair')
    a = ap.parse_args()
    tasks = []
    for l in open(a.list):
        r = json.loads(l); tasks.append((28, r['n'], tuple(r['p'])))
    t0 = time.time(); counts = {}; hard = []; exact = []; infs = []
    with open(a.outprefix + '_easy.jsonl', 'w') as fe:
        pool = Pool(a.procs)
        for i, (task, kind, rec, info, dt) in enumerate(pool.imap_unordered(one, tasks, chunksize=1), 1):
            counts[kind] = counts.get(kind, 0) + 1
            q, n, p = task
            if rec is not None:
                fe.write(json.dumps(rec, separators=(',', ':')) + '\n'); fe.flush()
            if kind == 'hard': hard.append(dict(q=28, n=n, p=list(p), margin=info))
            elif kind == 'exact': exact.append(dict(q=28, n=n, p=list(p), margin=info))
            elif kind == 'inf': infs.append(dict(q=28, n=n, p=list(p), info=str(info)))
            if i % 50 == 0:
                print('repair', i, '/', len(tasks), counts, 'elapsed %.1f' % (time.time()-t0), flush=True)
        pool.close(); pool.join()
    for name, arr in [('hard', hard), ('exact', exact), ('inf', infs)]:
        with open(a.outprefix + '_' + name + '.jsonl', 'w') as f:
            for r in arr: f.write(json.dumps(r, separators=(',', ':')) + '\n')
    print('REPAIR_DONE', counts, 'hard', len(hard), 'exact', len(exact), 'inf', len(infs), 'elapsed %.1f' % (time.time()-t0), flush=True)
    print('hard by n', {n: sum(1 for r in hard if r['n']==n) for n in sorted(set(r['n'] for r in hard))}, flush=True)
if __name__ == '__main__':
    main()
