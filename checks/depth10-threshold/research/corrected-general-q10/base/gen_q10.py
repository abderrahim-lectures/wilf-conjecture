#!/usr/bin/env python3
"""Generate exact rational dual certificates for q=10 base relaxation.

Each record stores exact dual y for the model whose objective bound is on
G_phi = W_0 - Phi_10(n), plus exact lower bound lb_phi.  Since
W_0 - B_10(n) = G_phi + shift(n), exact verification requires
  lb_phi + shift(n) > -1
for the B_10 certificate (and the stored dual must be exact-feasible).
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import q10_base as B
from lp_oracle import solve_float, rationalize
from exact_dual_q10 import exact_basis_cert

def verify_and_record(p, lam, mu, op, cache, target):
    m = B.base_model(p, lam, mu, op, cache=cache)
    val, marg = solve_float(m)
    y = None; lb = None
    if marg is not None:
        y, lb = rationalize(m, marg, target)
    if y is None:
        try:
            y, lb = exact_basis_cert(m, target)
        except Exception as e:
            return None, None, str(e)
    return y, lb, None

def work_profile(args):
    n, p, cells, skip_conc = args
    if skip_conc and all(x == 0 for x in p[1:]):
        return (n, p, [], [], {'concentrated': True})
    cache = B.profile_cache(p)
    out = []; bad = []; stats = {}
    shift = B.Phi(B.Q, n) - B.Bfun(B.Q, n)
    for lam, mu, op in cells:
        target = F(-1) - shift
        y, lb, err = verify_and_record(p, lam, mu, op, cache, target)
        if y is None:
            bad.append(dict(n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op), err=err))
        else:
            out.append(dict(n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            y=y, lb=[lb.numerator, lb.denominator]))
            stats[(str(lam), str(mu), int(op))] = str(lb)
    return (n, p, out, bad, stats)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('nlo', type=int); ap.add_argument('nhi', type=int)
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=4)
    ap.add_argument('--bad', default=None)
    ap.add_argument('--include-conc', action='store_true')
    ap.add_argument('--part', default='0/1')
    a = ap.parse_args()
    cells = B.cell_list(B.Q)
    tasks = []
    for n in range(a.nlo, a.nhi + 1):
        for p in B.profiles(n):
            tasks.append((n, p, cells, not a.include_conc))
    pi, pk = map(int, a.part.split('/'))
    tasks = [t for idx, t in enumerate(tasks) if idx % pk == pi]
    t0 = time.time(); ncert = 0; allbad = []; nprof = 0
    with gzip.open(a.out, 'wt') as fout, Pool(a.procs) as pool:
        for n, p, out, bad, stats in pool.imap_unordered(work_profile, tasks, chunksize=1):
            nprof += 1
            for rec in out:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n'); ncert += 1
            allbad.extend(bad)
            if bad:
                print('BAD', bad[:2], flush=True)
            if nprof % 20 == 0 or nprof == len(tasks):
                print(f'n={a.nlo}..{a.nhi} profiles {nprof}/{len(tasks)} certs {ncert} bad {len(allbad)} elapsed {time.time()-t0:.1f}s', flush=True)
    print('DONE profiles', nprof, 'certs', ncert, 'bad', len(allbad), 'time %.1f' % (time.time()-t0), flush=True)
    if a.bad:
        json.dump(allbad, open(a.bad, 'w'))
    if allbad:
        print('BAD sample', allbad[:5])

if __name__ == '__main__':
    main()
