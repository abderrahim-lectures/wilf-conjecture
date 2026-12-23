#!/usr/bin/env python3
"""Generate exact rational type-window LP dual certificates for
q in {8,10}, n=3, the three support-{1,2} profiles.
Float LP (scipy HiGHS) is discovery oracle only; saved duals are exact
rational vectors checked exactly by verify_lp_certs.py."""
import os, sys, json, time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, profile_cache, cells, solve_float
from exact_dual_helper import try_dual

def main():
    out = []
    for q in (8, 10):
        for pid, (pp, name) in enumerate([
            ((3,0,0,0,0,0,0,0), 'p0'),
            ((2,1,0,0,0,0,0,0), 'p1'),
            ((1,2,0,0,0,0,0,0), 'p2')]):
            p = tuple(list(pp[:2]) + [0]*(q-2))
            cache = profile_cache(p, q)
            # cell-free
            m = model(p, q, cellfree=True, cache=cache)
            val, marg = solve_float(m)
            y, lb = try_dual(m, marg)
            assert y is not None and lb is not None
            rec = dict(kind='cellfree', q=q, n=3, pid=pid, p=list(p),
                       N=m['N'], nrows=len(m['rows']), y=y,
                       lb=[lb.numerator, lb.denominator], float_oracle=val)
            out.append(rec)
            # cellwise
            for lam, mu, openf in cells(q):
                m = model(p, q, lam, mu, openf, cache=cache)
                val, marg = solve_float(m)
                y, lb = try_dual(m, marg)
                assert y is not None and lb is not None, (q,pid,lam,mu,openf,val)
                rec = dict(kind='cell', q=q, n=3, pid=pid, p=list(p),
                           lam=[lam.numerator,lam.denominator],
                           mu=[mu.numerator,mu.denominator], open=openf,
                           N=m['N'], nrows=len(m['rows']), y=y,
                           lb=[lb.numerator, lb.denominator], float_oracle=val)
                out.append(rec)
            print('done', q, pid, 'records', len(out), flush=True)
    path = os.path.join(HERE, 'certs', 'lp_typewindow_q8_q10.json')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    json.dump(out, open(path,'w'), separators=(',',':'))
    print('wrote', path, len(out))

if __name__ == '__main__':
    main()
