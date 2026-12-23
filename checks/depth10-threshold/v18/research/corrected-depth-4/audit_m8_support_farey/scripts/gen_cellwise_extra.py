#!/usr/bin/env python3
"""Extract exact rational cell-wise dual certificates for ALL Farey cells
of the 14 of the 148 open profiles whose cell-wise type-window LP minimum
over all cells exceeds H-1.  Float LP is oracle only; every stored dual is
checked exactly here.  A semigroup with parameter alpha lies in exactly
one cell (point or open interval) of cells(q), so one dual per cell gives
the profile-wide bound by integrality."""
import sys, os, json, time
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model, profile_cache, cells
from exact_dual_helper import solve_float, verify_dual, DENS
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def best_dual(m):
    v, marg = solve_float(m)
    if marg is None:
        return None, None
    best = None
    for den in DENS:
        y = []
        for i, val in enumerate(marg):
            if abs(val) < 1e-12:
                yi = F(0)
            else:
                yi = F(float(val)).limit_denominator(den)
            if yi != 0:
                y.append([i, yi.numerator, yi.denominator])
        try:
            lb = verify_dual(m, y)
        except AssertionError:
            continue
        if best is None or lb > best[1]:
            best = (y, lb)
    return best if best is not None else (None, None)

def main():
    d = json.load(open(os.path.join(HERE, 'work', 'cellwise_148.json')))
    targets = [z for z in d if z['status'] == 'PROVABLE']
    certs = []
    t0 = time.time()
    failed_profiles = []
    for z in targets:
        q, n, p, H = z['q'], z['n'], tuple(z['p']), z['H']
        cache = profile_cache(p, q)
        cl = cells(q)
        prof_recs = []
        ok = True
        worst = None
        for (lam, mu, op) in cl:
            m = model(p, q, lam, mu, op, cache=cache)
            y, lb = best_dual(m)
            if y is None or lb <= F(H) - 1:
                ok = False
                print('  exact dual failed', q, n, p, lam, mu, op, lb)
                break
            rec = dict(q=q, n=n, p=list(p), H=H,
                       lam=[lam.numerator, lam.denominator],
                       mu=[mu.numerator, mu.denominator], is_open=bool(op),
                       y=y, lb=[lb.numerator, lb.denominator],
                       N=m['N'], nrows=len(m['rows']))
            prof_recs.append(rec)
            if worst is None or lb < worst[0]:
                worst = (lb, lam, mu, op)
        if not ok:
            failed_profiles.append((q, n, list(p)))
            continue
        certs.extend(prof_recs)
        print(f'CELLWISE ALL-CELLS CERT q={q} n={n} p={p} H={H} '
              f'cells={len(prof_recs)} worst_lb={worst[0]} cell={worst[1]},{worst[2]},{worst[3]} '
              f'elapsed={time.time()-t0:.1f}s', flush=True)
    json.dump(certs, open(os.path.join(HERE, 'certs', 'cellwise_extra_certs.json'), 'w'))
    print('TOTAL records', len(certs), 'profiles', len(certs) > 0, 'failed', failed_profiles)
    # summary by profile
    from collections import Counter
    cnt = Counter((r['q'], r['n'], tuple(r['p'])) for r in certs)
    for k, v in sorted(cnt.items()):
        print('  profile', k, 'cells', v)

if __name__ == '__main__':
    main()
