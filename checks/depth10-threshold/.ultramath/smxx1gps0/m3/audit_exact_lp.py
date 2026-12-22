#!/usr/bin/env python3
"""Exact primal-dual optimality audit for all 3078 prior m4 type-window LPs.

For every profile q in {10,11,12}, n in {2,3,4,5}, reconstruct the primal
optimal vertex from a HiGHS basis in exact Fraction arithmetic, verify
primal feasibility A x <= b, x >= 0, and verify strong duality
const + c^T x == dual certificate value.  Thus C_T(p) is not merely a
dual lower bound but the exact rational LP optimum for every profile.
"""
import sys, os, json, gzip, time
from pathlib import Path
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import build_model, check_dual
from exact_lp import exact_primal_from_basis

ROOT = Path(__file__).resolve().parents[3]
PRIOR = ROOT / '.ultramath' / 'smxwy35aq' / 'm4'
QS = [10, 11, 12]; NS = [2, 3, 4, 5]

def main():
    t0 = time.time()
    total = 0; equal = 0; fails = []
    for q in QS:
        for n in NS:
            path = PRIOR / 'certs' / f'type_q{q}_n{n}.jsonl.gz'
            with gzip.open(path, 'rt') as f:
                for line in f:
                    r = json.loads(line); p = tuple(r['p']); total += 1
                    m = build_model(p, q)
                    lb = check_dual(m, r['y'], F(r['lb'][0], r['lb'][1]))
                    try:
                        x, obj = exact_primal_from_basis(m)
                    except Exception as e:
                        fails.append((q, p, 'primal ' + str(e))); continue
                    if obj == lb:
                        equal += 1
                    else:
                        fails.append((q, p, 'obj != lb', str(obj), str(lb)))
    print(f'profiles={total} primal_equals_dual={equal} failures={len(fails)} '
          f'time={time.time()-t0:.1f}s')
    for z in fails[:20]:
        print('FAIL', z)
    assert not fails and equal == total
    print('EXACT PRIMAL-DUAL OPTIMALITY AUDIT PASSED')

if __name__ == '__main__':
    main()
