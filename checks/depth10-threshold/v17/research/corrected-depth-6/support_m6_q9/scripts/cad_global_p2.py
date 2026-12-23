#!/usr/bin/env python3
"""Exact global minimum of C over 0<=alpha<=1/3 for q=9 profile (1,2,0^6).

Uses the exact integer/Fraction CAD evaluator of the accepted m8
cad_support.py (copied as scripts/cad_support_global.py; only the global
minC over all strata is used, NOT its old centroid query semantics).
Runtime ~70s single core unloaded.
"""
import os, sys, json, time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from cad_support_global import make_cad

t0 = time.time()
setup, run = make_cad(9, 3)
res = run(2, ())
out = dict(Q=9, prof=2, tmax='1/3', minC=res['minC'],
           arg_eta=res['arg'][4] if res['arg'] else None,
           cells=res['cells'], samples=res['samples'])
json.dump(out, open(os.path.join(HERE, 'work', 'cad_global_p2.json'), 'w'), indent=1)
print('GLOBAL minC', res['minC'], 'eta', out['arg_eta'],
      'cells', res['cells'], 'samples', res['samples'],
      'elapsed', round(time.time() - t0, 2))
