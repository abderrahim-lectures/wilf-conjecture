#!/usr/bin/env python3
"""Generate q=10 base certificates for full profiles with p_9>=1 (n=10)."""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import q10_base as B
import q10_full as BF
from lp_oracle import solve_float, rationalize
from exact_dual_q10 import exact_basis_cert

def work(args):
    n, p, cells = args
    cache = BF.profile_cache_full(p)
    out = []; bad = []
    shift = B.Phi(10, n) - B.Bfun(10, n)
    target = F(-1) - shift
    for lam, mu, op in cells:
        m = BF.base_model_full(p, lam, mu, op, cache=cache)
        val, marg = solve_float(m)
        y = None; lb = None
        if marg is not None:
            y, lb = rationalize(m, marg, target)
        if y is None:
            try:
                y, lb = exact_basis_cert(m, target)
            except Exception as e:
                bad.append(dict(n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op), err=str(e)))
                continue
        out.append(dict(n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                        y=y, lb=[lb.numerator, lb.denominator]))
    return n, p, out, bad

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int)
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=4)
    ap.add_argument('--bad', default=None)
    a = ap.parse_args()
    cells = B.cell_list(10)
    tasks = [(a.n, p, cells) for p in BF.profiles_full(a.n) if p[-1] >= 1]
    t0 = time.time(); ncert = 0; allbad = []; nprof = 0
    with gzip.open(a.out, 'wt') as fout, Pool(a.procs) as pool:
        for n, p, out, bad in pool.imap_unordered(work, tasks, chunksize=4):
            nprof += 1
            for rec in out:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n'); ncert += 1
            allbad.extend(bad)
            if bad: print('BAD', bad[:2], flush=True)
            if nprof % 500 == 0 or nprof == len(tasks):
                print(f'full p9>0 profiles {nprof}/{len(tasks)} certs {ncert} bad {len(allbad)} elapsed {time.time()-t0:.1f}s', flush=True)
    print('DONE full profiles', nprof, 'certs', ncert, 'bad', len(allbad), 'time %.1f' % (time.time()-t0))
    if a.bad: json.dump(allbad, open(a.bad, 'w'))

if __name__ == '__main__':
    main()
