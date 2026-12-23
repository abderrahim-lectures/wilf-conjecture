#!/usr/bin/env python3
"""Driver that produced work/exact_q9_p0_smallt.json: exact CAD query
certificate for q=9 profile (3,0^6) on 0<=alpha<=1/3 with queries
t=rho/183 (rho=0..8) and pruning above 8/183.  Takes ~20-25 min single core."""
import sys, os, json, time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from cad_support_exact import make_cad

t0 = time.time()
setup, run, cells_fn = make_cad(9, F(1, 3))
qs = [F(r, 183) for r in range(9)]
res = run(0, qs, prune_above=F(8, 183))
out = dict(Q=9, tmax='1/3', prune_above='8/183', queries=res['queries'],
           cells=res['cells'], evalsamples=res['samples'],
           minC_over_pruned=res['minC'], elapsed=round(time.time() - t0, 2),
           qarg=None)
json.dump(out, open(os.path.join(HERE, 'work', 'exact_q9_p0_smallt.json'), 'w'), indent=1)
print('DONE', res['queries'], 'cells', res['cells'], 'evalsamples', res['samples'])
