#!/usr/bin/env python3
"""Generate exact cell-free LP dual certificates for support-{1,2}, n=4 profiles (q=3..8)."""
import sys, os, json
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model
from exact_dual_helper import solve_float, try_dual

def prof(q, a, b):
    p = [0]*(q-1)
    p[0] = a+1
    if q >= 2: p[1] = b
    return tuple(p)

profiles = [(a,b) for a in range(0,4) for b in [3-a]]  # a+b=3, all support incl concentrated
out = []
for q in range(3, 9):
    for (a,b) in sorted(profiles):
        p = prof(q,a,b)
        if sum(p) != 4: continue
        m = model(p, q, cellfree=True)
        v, marg = solve_float(m)
        y, lb = try_dual(m, marg)
        assert y is not None, (q,a,b,v)
        print(f'q={q} a={a} b={b} p={p} vars={m["N"]} rows={len(m["rows"])} float={v:.6f} lb={lb} ({float(lb):.6f})')
        out.append(dict(q=q, n=4, a=a, b=b, p=list(p), y=y,
                        lb=[lb.numerator, lb.denominator], N=m['N'], nrows=len(m['rows'])))
json.dump(out, open(os.path.join(HERE, 'certs', 'lp_n4_q3_8.json'), 'w'), indent=1)
print('records', len(out))
