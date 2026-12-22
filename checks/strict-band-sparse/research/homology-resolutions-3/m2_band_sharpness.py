#!/usr/bin/env python3
"""Direction d4 (member m2, swarm smxx4q454):
exact band-polytope minimum L_q(n) for concentrated profiles, strict
non-attainment of B_q(n) for all q>=7, and exact small-range checks.

All assertions use Python integers only (math.comb); no floating point.
Reproduce from the repository root with:
    python3 research/homology-resolutions-3/m2_band_sharpness.py
Outputs a JSON certificate next to this file and prints a summary.
"""
import json
import os
import sys
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
_p = HERE
while not os.path.isdir(os.path.join(_p, 'research', 'homology-resolutions')):
    _p = os.path.dirname(_p)
REPO = _p
sys.path.insert(0, os.path.join(REPO, 'research', 'homology-resolutions'))
from homlib import semigroup_invariants  # exact integer implementation


def Hbin(n, m):
    """H_m = binom(n+m-1, m), with H_0 = 1."""
    return comb(n + m - 1, m)


def Bcoef(n, r):
    """Band coefficient B_r = binom(n+r-2, r) for r >= 2."""
    return comb(n + r - 2, r)


def Phi(q, n):
    """The shifted-family value n^2 - binom(n+q-2, q-1)."""
    return n * n - comb(n + q - 2, q - 1)


def Bq_direct(q, n):
    """B_q(n) = min_{1<=k<=q} (q-k)(n^2 - binom(n+k-1,k)); exact."""
    U = 1
    best = None
    arg = None
    for k in range(0, q + 1):
        if k >= 1:
            U = U * (n + k - 1) // k
            val = (q - k) * (n * n - U)
            if best is None or val < best:
                best = val
                arg = k
    return best, arg


def L_boolean_direct(q, n):
    """Minimum of F(lambda) over feasible Boolean suffix arrays of the
    concentrated band polytope (with the level-window relations
    lambda_{r,w}=lambda_{r,w+1} for w>=r).  Exact integer sum over k."""
    best = None
    arg = None
    for k in range(1, q + 1):
        F = n * (n - 1) * (q - 1)
        for r in range(2, k + 1):
            # minimal feasible suffix length t_r for max active row k
            t = max(1, q + 2 - 2 * r, k + 1 - r)
            F += Bcoef(n, r) * (n * (t - 1) - q)
        if best is None or F < best:
            best = F
            arg = k
    return best, arg


def L_closed(q, n):
    """Closed form of the same minimum:
    low branch  1<=k<=floor((q+1)/2):
        F_k = H_k (n(q+1-2k)+2k-q) - n
    high branch k>floor((q+1)/2), put a=q+1-k:
        F_k = a H_a + (k-q) H_k - n.
    """
    best = None
    arg = None
    for k in range(1, (q + 1) // 2 + 1):
        F = Hbin(n, k) * (n * (q + 1 - 2 * k) + 2 * k - q) - n
        if best is None or F < best:
            best = F
            arg = ('low', k)
    for a in range(1, q // 2 + 1):
        k = q + 1 - a
        F = a * Hbin(n, a) + (k - q) * Hbin(n, k) - n
        if F < best:
            best = F
            arg = ('up', a, k)
    return best, arg


def main():
    cert = {'checks': {}, 'tables': {}, 'witnesses': {}}

    # 1. Closed form equals direct Boolean optimization.
    for q in range(1, 15):
        for n in range(1, 9):
            a, _ = L_closed(q, n)
            b, _ = L_boolean_direct(q, n)
            assert a == b, ('closed/direct mismatch', q, n, a, b)
    cert['checks']['closed_equals_direct'] = 'q=1..14, n=1..8: PASS'

    # 2. Strict non-attainment for 7 <= q <= 150 and 2 <= n <= q-1.
    #    (The report proves L_q(n) >= B_q(n)+1 for every q>=7, 2<=n<=q-1.)
    eq_cases = []
    min_gap = None
    for q in range(7, 151):
        for n in range(2, q):
            l, _ = L_closed(q, n)
            b, _ = Bq_direct(q, n)
            assert l >= b + 1, ('nonattainment failed', q, n, l, b)
            gap = l - b
            if min_gap is None or gap < min_gap:
                min_gap = gap
            if gap == 1:
                eq_cases.append([q, n, l, b])
    assert eq_cases == [[7, 2, -3, -4]], eq_cases
    cert['checks']['L_ge_B_plus_1_q7_150'] = {
        'range': '7<=q<=150, 2<=n<=q-1',
        'min_gap_L_minus_B': min_gap,
        'equality_cases': eq_cases,
        'count_pairs': sum(q - 2 for q in range(7, 151)),
    }

    # 3. Criterion B_q(n)=Phi_q(n) iff q<=6 or n=1 or n>=q (q>=4).
    for q in range(4, 31):
        for n in range(1, 41):
            lhs = (Bq_direct(q, n)[0] == Phi(q, n))
            rhs = (q <= 6 or n == 1 or n >= q)
            assert lhs == rhs, ('Phi criterion mismatch', q, n, lhs, rhs)
    cert['checks']['Bq_equals_Phi_criterion'] = 'q=4..30, n=1..40: PASS'

    # 4. Where the old band minimum equals Phi_q(n), 7<=q<=80.
    l_eq_phi = []
    for q in range(7, 81):
        for n in range(2, q):
            l, arg = L_closed(q, n)
            if l == Phi(q, n):
                l_eq_phi.append([q, n, arg])
    cert['checks']['L_equals_Phi_q7_80'] = l_eq_phi

    # 5. Tables of B_q, Phi_q, L_q for small ranges.
    table = []
    for q in range(7, 16):
        for n in range(2, q):
            b, kb = Bq_direct(q, n)
            l, kl = L_closed(q, n)
            table.append({'q': q, 'n': n, 'B_q': b, 'k_min': kb,
                          'Phi_q': Phi(q, n), 'L_q': l, 'L_arg': kl,
                          'gap_L_minus_B': l - b})
    cert['tables']['q7_to_15'] = table

    # 6. Sharpness witness at (7,2): W0-rho = L_7(2) = B_7(2)+1 = -3.
    inv = semigroup_invariants([9, 11, 59, 61], 58)
    assert inv['m'] == 9 and inv['c'] == 58 and inv['q'] == 7
    assert inv['rho'] == 5 and inv['n'] == 2
    assert inv['pj'][1:7] == [2, 0, 0, 0, 0, 0], inv['pj']
    assert inv['W0'] - inv['rho'] == -3
    l72, _ = L_closed(7, 2)
    b72, _ = Bq_direct(7, 2)
    assert l72 == -3 and b72 == -4
    cert['witnesses']['q7_n2_sharp'] = {
        'generators_with_tail': [9, 11, 59, 61],
        'conductor': 58,
        'm': inv['m'], 'q': inv['q'], 'rho': inv['rho'], 'n': inv['n'],
        'profile': inv['pj'][1:7], 'alpha': inv['alpha'],
        'W0': inv['W0'], 'W': inv['W'],
        'W0_minus_rho': inv['W0'] - inv['rho'],
        'B_7_2': b72, 'L_7_2': l72,
        'gap_over_B': inv['W0'] - inv['rho'] - b72,
    }

    # 7. Shifted-family sanity examples attaining Phi_q(n) (q=7..10,n=2..4).
    def shifted_params(q, n):
        B = [0] + [q ** i for i in range(n - 2)]
        D = B[-1]
        K = max((q - 2) * D + 1, D + 2)
        m = (q - 1) * (K + D) + 1
        rho = m - 2 * K
        c = q * m - rho
        a = m + K
        gens = [m] + [a + b for b in B]
        return gens, c

    shifted_rows = []
    for q in range(7, 11):
        for n in range(2, 5):
            if n >= q:
                continue
            gens, c = shifted_params(q, n)
            inv2 = semigroup_invariants(gens, c)
            assert inv2['q'] == q and inv2['n'] == n
            assert inv2['W0'] - inv2['rho'] == Phi(q, n)
            shifted_rows.append({'q': q, 'n': n, 'm': inv2['m'], 'c': c,
                                 'rho': inv2['rho'], 'W0': inv2['W0'],
                                 'W0_minus_rho': inv2['W0'] - inv2['rho']})
    cert['witnesses']['shifted_Phi_rows'] = shifted_rows

    out = os.path.join(HERE, 'm2_band_sharpness_cert.json')
    with open(out, 'w') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write('\n')
    print('ALL BAND/SHARPNESS CHECKS PASSED')
    print('pairs checked 7<=q<=150,2<=n<=q-1:',
          cert['checks']['L_ge_B_plus_1_q7_150']['count_pairs'])
    print('equality L=B+1 cases:', eq_cases)
    print('L=Phi cases 7<=q<=80:', l_eq_phi)
    print('witness (7,2): W0-rho =', inv['W0'] - inv['rho'],
          'B_7(2)=', b72, 'L_7(2)=', l72)
    print('certificate:', out)


if __name__ == '__main__':
    main()
