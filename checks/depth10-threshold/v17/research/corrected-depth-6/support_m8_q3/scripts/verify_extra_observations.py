#!/usr/bin/env python3
"""Exact checks of the extra observations in REPORT.md:
  * q=5, n=4, profile (4,0,0,0): explicit witness W0=0 (m=139, rho=0,
    u=(6,27,26)), strictly below the corrected-depth-5 finite-box minimum
    W0=11 for m<=40 (so that finite box is not a global minimum).
  * Exact residual-window arithmetic from the cellwise dual certificates
    against the reported finite-box minima (printed, not a proof of global
    minima).
"""
import sys, os, json
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from eval_semigroup import evaluate_rho

def main():
    r = evaluate_rho(139, 0, [1, 1, 1], [6, 27, 26], 5)
    assert r['valid'] and r['q'] == 5 and r['rho'] == 0
    assert r['profile'] == (4, 0, 0, 0) and r['n'] == 4
    assert r['W0'] == 0, r['W0']
    print('q=5,n=4 profile (4,0,0,0) witness m=139 rho=0 u=(6,27,26):',
          '|L|=', r['L'], 'd_5=', r['dq'], 'p_5=', r['pq'], 'W0=', r['W0'], 'OK')

    d4 = json.load(open(os.path.join(HERE, 'certs', 'cellwise_n4_q3_8.json')))
    from collections import defaultdict
    g = defaultdict(list)
    for rec in d4:
        g[(rec['q'], rec['a'], rec['b'])].append(F(rec['lb'][0], rec['lb'][1]))
    boxmin = {(5,0,3):5,(5,1,2):4,(5,2,1):7,(5,3,0):11,
              (6,0,3):6,(6,1,2):17,(6,2,1):20,(6,3,0):35,
              (7,0,3):5,(7,1,2):31,(7,2,1):51,(7,3,0):72}
    boxM = {5:40, 6:30, 7:24}
    print('residual windows relative to reported finite-box minima:')
    for q in (5, 6, 7):
        for a in range(4):
            b = 3 - a
            lb = min(g[(q, a, b)])
            M0 = boxmin[(q, a, b)]
            # for any m > M and rho >= M0 - lb, W0 = C+rho >= lb+rho >= M0
            Rmax = M0 - 1 - lb
            print(f'  q={q} a={a} b={b} minLB={lb} boxM={boxM[q]} boxmin={M0}'
                  f' => W0>=boxmin whenever rho>{Rmax} (residual 0<=rho<={Rmax})')
    print('EXTRA OBSERVATIONS VERIFIED')

if __name__ == '__main__':
    main()
