#!/usr/bin/env python3
"""Discovery-only float scan of the 395 q=28 open residual profiles.

For each profile: build its cell-free relaxation (exact Fractions/ints),
solve the LP in floating point (HiGHS oracle), and compare the resulting
bound L0 + (Phi-Bfun) with -1.  Output is exploration data only; no
certificate is asserted from floats.
"""
import os, sys, json, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(HERE, '..', 'lib'))
import models_Q as MQ
import model_free as MF

Q = 28
OPEN = os.path.join(ROOT, 'research/corrected-depth-6/depth28/q28_open_residual_v2.json')


def scan(task):
    idx, p = task
    n = sum(p)
    t0 = time.time()
    try:
        cache = MF.profile_cache(p, Q)
        model = MF.build_free(p, Q, cache)
        shift = MF.Phi(Q, n) - MF.Bfun(Q, n)
        target = -1 - shift
        if all(x >= 0 for x in model['c']):
            val = float(model['const'])
            return dict(i=idx, n=n, p=list(p), N=model['N'], nrows=len(model['rows']),
                        val=val, target=float(target), status='nonneg', dt=time.time()-t0)
        val, marg = MQ.solve_float(model)
        if val is None:
            return dict(i=idx, n=n, p=list(p), N=model['N'], nrows=len(model['rows']),
                        val=None, target=float(target), status='inf', dt=time.time()-t0)
        status = 'lp_pos' if val > float(target) else 'lp_nonpos'
        return dict(i=idx, n=n, p=list(p), N=model['N'], nrows=len(model['rows']),
                    val=val, target=float(target), margin=val-float(target),
                    status=status, dt=time.time()-t0)
    except Exception as e:
        return dict(i=idx, n=n, p=list(p), status='error', err=repr(e), dt=time.time()-t0)


def main():
    profs = [tuple(p) for p in json.load(open(OPEN))]
    tasks = list(enumerate(profs))
    out = os.path.join(HERE, '..', 'work', 'open_free_scan.jsonl')
    t0 = time.time()
    with open(out, 'w') as fo, Pool(2) as pool:
        from collections import Counter
        cnt = Counter()
        for k, rec in enumerate(pool.imap_unordered(scan, tasks, chunksize=1), 1):
            fo.write(json.dumps(rec, separators=(',', ':')) + '\n'); fo.flush()
            cnt[rec['status']] += 1
            if k % 25 == 0:
                print(k, '/', len(tasks), dict(cnt), 'elapsed %.1f' % (time.time()-t0), flush=True)
    print('DONE', dict(cnt), 'elapsed %.1f' % (time.time()-t0), flush=True)


if __name__ == '__main__':
    main()
