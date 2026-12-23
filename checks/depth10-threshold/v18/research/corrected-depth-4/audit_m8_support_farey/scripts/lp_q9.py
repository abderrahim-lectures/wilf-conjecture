#!/usr/bin/env python3
"""Exact cell-free LP dual certificates for q=9 n=3 support-{1,2} profiles."""
import sys, os, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model
from exact_dual_helper import solve_float, try_dual
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
q = 9; n = 3
profs = {0:(3,0,0,0,0,0,0,0), 1:(2,1,0,0,0,0,0,0), 2:(1,2,0,0,0,0,0,0)}
out = []
for pid, p in profs.items():
    m = model(p, q, cellfree=True)
    v, marg = solve_float(m)
    y, lb = try_dual(m, marg)
    assert y is not None, (pid, v)
    print('prof', pid, 'p', p, 'vars', m['N'], 'rows', len(m['rows']), 'float', v, 'exact lb', lb)
    out.append(dict(q=q, n=n, pid=pid, p=list(p), y=y, lb=[lb.numerator, lb.denominator], N=m['N'], nrows=len(m['rows'])))
json.dump(out, open(os.path.join(HERE, 'certs', 'lp_q9_certs.json'), 'w'))
