#!/usr/bin/env python3
"""Exact integer certificate for a q=2, eta=2, H_margin=2 counterexample.

This refutes:
  (i) the q=2 strictness conjecture (m8 C2): H_margin=2, e<m, r<e, eta>=2;
  (ii) the observed q=2 inequality red <= s + max(0, H_margin-2) (m6 (5.1)),
       since red = m-r = 6 > 5 = s while H_margin=2;
  (iii) the eta>=2 "only S3,S4" part of the equality conjecture (m8 C1):
       this is a third q=2 semigroup, outside S3 and S4.
All arithmetic is exact Python integer arithmetic; no floating point.
"""
import json
from pathlib import Path

from verify_equal_typeI import (valid_kunz, s_from_k, stats_from_k,
                                ideal_stats)

HERE = Path(__file__).resolve().parent


def qvector_to_boundary(st, qvec, Cmax):
    """Inverse of m6 Theorem 1 for a chosen Cmax (multiple of m)."""
    m = st['m']
    w = st['w']
    assert len(qvec) == m and qvec[0] == 0
    cvec = [None] * m
    for p in range(m):
        i = (-p) % m
        cvec[i] = Cmax - qvec[p] * m - p
    lam = []
    for i in range(m):
        assert cvec[i] >= w[i] and (cvec[i] - w[i]) % m == 0
        lam.append((cvec[i] - w[i]) // m)
    assert lam[0] >= 1 and all(x >= 0 for x in lam)
    return tuple(lam), cvec


def main():
    m = 10
    k = [0, 1, 2, 1, 1, 2, 2, 2, 2, 2]
    U = [1, 3, 4]
    qvec = [0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
    assert valid_kunz(k)
    st = stats_from_k(k)

    # Exact semigroup invariants
    assert st['m'] == 10
    assert st['q'] == 2
    assert st['rho'] == 0
    assert st['s'] == 5 and st['e'] == 5
    assert st['ell'] == 5 and st['c'] == 20 and st['W'] == 5
    assert [r for r in range(1, m) if k[r] == 1] == U
    assert st['D_q'] == len(U) == 3

    # q-vector feasibility, sum eta=2 and red=m-r=6
    assert sum(qvec) == 2
    A = set(U)
    red_positions = []
    for x in range(m):
        ok = False
        for y in range(m):
            if y == x:
                continue
            j = (y - x) % m
            kk = 1 if j in A else 2
            ind = 1 if y < x else 0
            if qvec[y] - qvec[x] == kk + ind:
                ok = True
                break
        if ok:
            red_positions.append(x)
    assert red_positions == [0, 1, 3, 5, 6, 8]
    assert len(red_positions) == 6
    assert len(red_positions) > st['s']

    # Concrete proper ideal boundaries for Cmax=100 and 1000 (shift family)
    witnesses = []
    for Cmax in (100, 1000):
        lam, _ = qvector_to_boundary(st, qvec, Cmax)
        dat = ideal_stats(st, lam)
        assert dat['eta'] == 2
        assert dat['r'] == m - len(red_positions) == 4
        assert dat['r'] < st['e']
        assert dat['Hm'] == 2
        assert dat['type'] == 'I'
        witnesses.append({
            'Cmax': Cmax, 'lambda': list(lam), 'r': dat['r'],
            'delta': dat['delta'], 'alpha': dat['alpha'],
            'eta': dat['eta'], 'H_margin': dat['Hm'],
            'G_margin': (st['e'] + dat['r']) * (st['ell'] + dat['eta']) - 2 * st['c'],
            'slack': dat['Hm'] + (dat['r'] - 1) * (st['ell'] + dat['eta'])
                     + (st['e'] + dat['r'] - 2) * dat['alpha'],
            'type': dat['type']
        })

    # H_margin formula for arbitrary eta (for context)
    H2 = (st['e'] + 1) * (st['ell'] + 2) - 2 * st['c']
    assert H2 == 2
    H3 = (st['e'] + 1) * (st['ell'] + 3) - 2 * st['c']
    assert H3 == 8

    out = {
        'm': m, 'k': k, 'A': U, 'q_vector': qvec,
        'semigroup': {
            'm': st['m'], 'q': st['q'], 'rho': st['rho'], 'c': st['c'],
            'ell': st['ell'], 'W': st['W'], 'e': st['e'], 's': st['s'],
            'D_q': st['D_q']
        },
        'red_positions': red_positions,
        'red': len(red_positions),
        'witnesses': witnesses,
        'H_margin_eta2': H2,
        'H_margin_eta3': H3,
        'refuted_inequality': 'red <= s + max(0, H_margin(2)-2): 6 <= 5 is false'
    }
    with open(HERE / 'certificate_counterexample_q2.json', 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=2, sort_keys=True)
    print('ALL CHECKS PASSED')
    print('q=2 counterexample: m=10, A={1,3,4}, eta=2, H_margin=2, '
          'r=4<e=5, red=6>s=5')


if __name__ == '__main__':
    main()
