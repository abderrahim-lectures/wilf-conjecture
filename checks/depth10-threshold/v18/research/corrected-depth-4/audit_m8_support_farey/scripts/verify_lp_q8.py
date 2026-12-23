#!/usr/bin/env python3
"""Exact verifier for certs/lp_q8_certs.json: cell-free type-window LP
duals for q=8 n=3, profiles p=(3,0^6),(2,1,0^5),(1,2,0^5).
All arithmetic Python int / Fraction; checks every variable."""
import sys, os, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXPECT = {0: F(-29), 1: F(-38), 2: F(-44)}
PROFS = {0: (3,0,0,0,0,0,0), 1: (2,1,0,0,0,0,0), 2: (1,2,0,0,0,0,0)}

def main():
    recs = json.load(open(os.path.join(HERE, 'certs', 'lp_q8_certs.json')))
    assert len(recs) == 3
    ids = set()
    for rec in recs:
        q, n, pid, p = rec['q'], rec['n'], rec['pid'], tuple(rec['p'])
        assert (q, n, p) == (8, 3, PROFS[pid])
        ids.add(pid)
        m = model(p, q, cellfree=True)
        assert m['N'] == rec['N'] and len(m['rows']) == rec['nrows']
        acc = [F(0)] * m['N']; dobj = F(0); seen = set()
        for ri, num, den in rec['y']:
            assert isinstance(ri, int) and 0 <= ri < len(m['rows']) and ri not in seen
            seen.add(ri)
            yi = F(num, den)
            assert yi <= 0, ('positive dual', ri, yi)
            d, ub = m['rows'][ri]
            dobj += yi * F(ub)
            for k, a in d.items():
                acc[k] += yi * F(a)
        for k in range(m['N']):
            assert acc[k] <= m['c'][k], ('dual infeasible', pid, k, acc[k], m['c'][k])
        lb = m['const'] + dobj
        assert lb == F(*rec['lb']), (pid, lb, rec['lb'])
        assert lb == EXPECT[pid], (pid, lb, EXPECT[pid])
        print(f'LP PASS prof={pid} p={p} vars={m["N"]} rows={len(m["rows"])} '
              f'dual_support={len(seen)} exact C>=LB={lb}')
    assert ids == {0, 1, 2}
    print('EXACT Q8 LP DUAL CERTIFICATES PASSED: 3 records')

if __name__ == '__main__':
    main()
