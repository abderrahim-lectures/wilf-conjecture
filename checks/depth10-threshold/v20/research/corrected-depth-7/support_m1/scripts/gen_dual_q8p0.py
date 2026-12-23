#!/usr/bin/env python3
"""Generate exact rational LP dual certificates bounding integer (p,q)
of every zero-mnv bad stratum/rho pair for q=8 profile (3,0^6).
Float LP is oracle only; saved duals are exact rational.  Adapted from
support_m6_q9/scripts/gen_dual_bounds.py (same exact verification)."""
import os, sys, json
from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import q8p0_model as M
from dual_util import solve_subset, find_dual, find_farkas

def main():
    recs = M.load_records(os.path.join(HERE, 'work', 'bad_q8_p0_smallrho.jsonl'))
    hyp, S = M.make_hyp()
    entries = []
    survivors = []
    skipped_pos = 0
    for i, rec in enumerate(recs):
        mn = F(*rec['mnv'])
        if mn > 0:
            # alpha >= mn > 0 on closure -> m <= rho/mn; check < M0
            for rho in rec['hits']:
                assert F(rho) / mn < M.M0, (i, rho)
                skipped_pos += 1
            continue
        cons = M.sign_constraints(rec, hyp)
        mode = M.pinch_mode(rec, cons)
        assert mode == 'half', (i, mode)
        for rho in rec['hits']:
            rows, bs = M.dual_rows(cons, rho, mode)
            rows_np = np.array(rows, float); bs_np = np.array(bs, float)
            entry = {'i': i, 'rho': rho, 'mode': mode}
            chk = linprog([0.0, 0.0, 0.0], A_ub=rows_np, b_ub=bs_np,
                          bounds=[(M.M0, None), (None, None), (None, None)],
                          method='highs')
            if chk.status == 2:
                fk = find_farkas(rows, bs)
                assert fk is not None, ('no farkas', i, rho)
                entry['farkas'] = [[idx, l.numerator, l.denominator] for idx, l in fk]
                entries.append(entry)
                continue
            assert chk.status == 0, ('chk status', chk.status, i, rho)
            bounds = {}
            for name, j, sgn in (('min_p', 1, -1), ('max_p', 1, 1),
                                 ('min_q', 2, -1), ('max_q', 2, 1)):
                if sgn == -1:
                    c = [0.0, 0.0, 0.0]; c[j] = 1.0
                    target = [0, 0, 0]; target[j] = -1
                else:
                    c = [0.0, 0.0, 0.0]; c[j] = -1.0
                    target = [0, 0, 0]; target[j] = 1
                res = linprog(c, A_ub=rows_np, b_ub=bs_np,
                              bounds=[(M.M0, None), (None, None), (None, None)],
                              method='highs')
                if res.status != 0:
                    raise RuntimeError(('LP status', i, rho, name, res.status, res.message))
                marg = res.ineqlin.marginals if hasattr(res, 'ineqlin') else None
                sol = find_dual(rows, bs, target, res.x, marg)
                if sol is None:
                    sol = find_dual(rows, bs, target, res.x, None if marg is None else -marg)
                if sol is None:
                    raise RuntimeError(('no exact dual', i, rho, name))
                val = sum(l * bs[idx] for idx, l in sol)
                if sgn == -1:
                    bounds[name] = -val
                else:
                    bounds[name] = val
                entry[name] = [[idx, l.numerator, l.denominator] for idx, l in sol]
            LBp, UBp = bounds['min_p'], bounds['max_p']
            LBq, UBq = bounds['min_q'], bounds['max_q']
            if LBp > UBp or LBq > UBq:
                raise RuntimeError(('bad interval', i, rho, LBp, UBp, LBq, UBq))
            lo_p = -((-LBp.numerator) // LBp.denominator)
            hi_p = UBp.numerator // UBp.denominator
            lo_q = -((-LBq.numerator) // LBq.denominator)
            hi_q = UBq.numerator // UBq.denominator
            found = []
            ncand = 0
            for p in range(lo_p, hi_p + 1):
                for q in range(lo_q, hi_q + 1):
                    ncand += 1
                    if M.strict_m_feasible(cons, rho, mode, p, q):
                        found.append((p, q))
            entry['info'] = {'LBp': [LBp.numerator, LBp.denominator],
                             'UBp': [UBp.numerator, UBp.denominator],
                             'LBq': [LBq.numerator, LBq.denominator],
                             'UBq': [UBq.numerator, UBq.denominator],
                             'ncand': ncand}
            entries.append(entry)
            if found:
                survivors.append((i, rho, mode, found))
        if (i + 1) % 25 == 0:
            print('done rec', i + 1, 'entries', len(entries), 'survivors', len(survivors), flush=True)
    out = {'Q': 8, 'prof': 0, 'M0': M.M0, 'nentries': len(entries),
           'skipped_positive_mnv_pairs': skipped_pos,
           'entries': entries, 'survivors': survivors}
    path = os.path.join(HERE, 'certs', 'dual_bounds_q8p0.json')
    json.dump(out, open(path, 'w'))
    print('TOTAL entries', len(entries), 'skipped_pos', skipped_pos,
          'survivors', len(survivors))
    if survivors:
        print('SURVIVORS', survivors[:20])

if __name__ == '__main__':
    main()
