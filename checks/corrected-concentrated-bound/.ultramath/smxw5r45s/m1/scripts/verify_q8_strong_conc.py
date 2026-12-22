#!/usr/bin/env python3
"""Exact verification of the q=8 concentrated strong-form certificates:
W_0(S)-rho >= Phi_8(n) for concentrated profiles p=(n,0,0,0,0,0), n=3..7.
Uses the union cell (0,1) model (const includes +1 extra), so target is >0.
n=2 is Theorem B; n>=8 is Theorem A (concentrated strong form, n>=q=8)."""
import sys, json, os
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'scripts'))
from qmodel import build_model
from verify_q8_all import verify_lp, verify_tree

def main():
    base = sys.argv[1] if len(sys.argv) > 1 else '.'
    data = json.load(open(os.path.join(base, 'certs/q8_strong_conc.json')))
    seen = set()
    minlb = None
    for rec in data:
        n = rec['n']; p = tuple(rec['p'])
        m = build_model(p, F(0), F(1), True, with_C=(('tree' in rec)), q=8)
        if 'tree' in rec:
            lb = verify_tree(m, rec['tree'])
        else:
            # verify_lp targets > -1 by default; use custom target 0
            y = [F(0)] * len(m['rows'])
            for i, num, den in rec['y']: y[i] = F(num, den)
            for yi in y:
                if yi > 0: raise AssertionError('sign')
            acc = [F(0)] * len(m['c'])
            for i, yi in enumerate(y):
                if yi == 0: continue
                d, ub = m['rows'][i]
                for k, v in d.items(): acc[k] += yi * v
            for k in range(len(acc)):
                if acc[k] > m['c'][k]: raise AssertionError(('dual', k))
            lb = m['const'] + sum(y[i] * m['rows'][i][1] for i in range(len(y)))
            if lb <= 0: raise AssertionError(('bound <=0', lb))
        if minlb is None or lb < minlb[0]: minlb = (lb, n)
        seen.add(n)
    assert seen == {3, 4, 5, 6, 7}, seen
    print('EXACT VERIFICATION PASSED: q=8 concentrated strong form n=3..7; min lower =', minlb)

if __name__ == '__main__':
    main()
