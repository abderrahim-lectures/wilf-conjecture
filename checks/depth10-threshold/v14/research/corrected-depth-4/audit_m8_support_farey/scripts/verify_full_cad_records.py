#!/usr/bin/env python3
"""Verify the recorded full-alpha exact CAD certificates and account for
the 148 open non-concentrated profiles.  Checks:
 * every full-CAD JSON has exact H value from h_farey.H_cell, positive
   integer cells/samples, and minC equal to the recorded expected value;
 * every full CAD resolved exception profile has minC >= H;
 * cellwise certificates (14 profiles) and full CAD (22 profiles) account
   for exactly 35 of the 148 exceptions (one profile, q=9 n=3 (2,0,1),
   has both kinds of proof), leaving 113 open.
Exact integer/rational checks only.  (Re-running the CAD computations is
done by verify_full_cad.sh.)"""
import sys, os, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from h_farey import H_cell
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

EXPECT_N3 = {
 (8,2,3,False): -7,
 (9,1,2,False): -39, (9,1,3,False): -9, (9,2,2,True): -42, (9,2,3,False): -12,
 (10,1,2,False): -49, (10,1,3,False): -9, (10,2,2,True): -52, (10,2,3,False): -12,
 (11,1,2,False): -60, (11,1,3,False): -15, (11,2,2,True): -63,
 (11,2,3,False): -18, (11,2,4,False): -8, (11,3,3,True): -18,
 (12,1,3,False): -15, (12,2,3,False): -18, (12,2,4,False): -6, (12,3,3,True): -21,
}
EXPECT_SUP = {(7,1): -22, (7,2): -25, (8,1): -30, (8,2): -33}

def main():
    # 1. full CAD JSON records
    for (Q,l1,l2,ordered), exp in sorted(EXPECT_N3.items()):
        fn = os.path.join(HERE, 'work', f'cadfull_Q{Q}_L{l1}_{l2}_{int(ordered)}.json')
        d = json.load(open(fn))
        H = H_cell(Q, 3)[0]
        assert d['Q'] == Q and d['l1'] == l1 and d['l2'] == l2 and d['ordered'] == ordered
        assert d['H'] == H and d['minC'] == exp, (fn, d['minC'], exp)
        assert d['minC'] >= H
        assert isinstance(d['cells'], int) and d['cells'] > 0
        assert isinstance(d['samples'], int) and d['samples'] > 0
        print(f'FULL CAD RECORD PASS Q={Q} L=({l1},{l2},{int(ordered)}) p={d["p"]} '
              f'minC={d["minC"]} >= H={H}')
    for (Q, P), exp in sorted(EXPECT_SUP.items()):
        fn = os.path.join(HERE, 'work', f'cadfull_q{Q}_p{P}.json')
        if not os.path.exists(fn):
            fn = os.path.join(HERE, 'work', f'cadfull_support12_q{Q}_p{P}_fromlog.json')
        d = json.load(open(fn))
        H = H_cell(Q, 3)[0]
        assert d['Q'] == Q and d['minC'] == exp, (fn, d['minC'], exp)
        assert exp >= H
        print(f'FULL CAD RECORD PASS Q={Q} prof={P} minC={exp} >= H={H}')
    # 2. accounting
    exc = json.load(open(os.path.join(HERE, 'certs', 'open_148_profiles.json')))
    excset = {(z['q'], tuple(z['p'])) for z in exc}
    assert len(excset) == 148
    summ = json.load(open(os.path.join(HERE, 'certs', 'resolved_summary.json')))
    assert summ['total_open_148'] == 148
    assert summ['union_resolved_count'] == 35 and summ['remaining_count'] == 113
    rem = json.load(open(os.path.join(HERE, 'certs', 'remaining_open_after_m8.json')))
    assert len(rem) == 113
    res = {(r[0], tuple(r[1])) for r in summ['cellwise_resolved']}
    assert len(res) == 14
    fcad = {(r[0], tuple(r[1])) for r in summ['fullCAD_resolved_in_148']}
    assert len(fcad) == 22
    assert len(res & fcad) == 1 and (9, (2,0,1,0,0,0,0,0)) in (res & fcad)
    assert len(res | fcad) == 35
    assert len(excset - (res | fcad)) == 113
    print('ACCOUNTING PASS: 148 = 14 cellwise + 22 full-CAD - 1 overlap + 113 remaining')
    print('ALL FULL-CAD RECORD AND ACCOUNTING CHECKS PASSED')

if __name__ == '__main__':
    main()
