#!/usr/bin/env python3
"""Exact verification of all depth q=3, n=4 support-{1,2} (i.e. all depth-3
n=4) exact minima:
    (p1,p2) = (4,0): min W0 = 0
              (3,1): min W0 = 3
              (2,2): min W0 = 1
              (1,3): min W0 = 1

Ingredients, all checked here with exact Python int / Fraction arithmetic:
 1. The cellwise exact rational LP dual certificates of
    certs/cellwise_n4_q3_8.json (rebuilt and rechecked variable by variable).
 2. Two small combinatorial lemmas (finite case checks) for the rho=1,2
    (and rho=1..6) boundary windows that the LP relaxation leaves open.
 3. Four explicit witnesses evaluated from generators by an independent
    exact Dijkstra / Apéry-set routine (scripts/eval_semigroup.py).
 4. The exact assembly inequalities.
No floating point is used anywhere in this verifier.
"""
import sys, os, json, hashlib
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, cells, profile_cache
from eval_semigroup import evaluate_rho
import verify_cellwise_n4 as vc

PROFILE_NAMES = {(3, 1): (2, 1), (2, 2): (1, 2), (1, 3): (0, 3), (4, 0): (3, 0)}

def cell_lbs_for(q, a, b):
    data = json.load(open(vc.CERT))
    out = {}
    p = tuple([a + 1, b] + [0] * (q - 3))
    cache = profile_cache(p, q)
    for r in data:
        if (r['q'], r['a'], r['b']) != (q, a, b):
            continue
        lam = F(r['cell'][0]); mu = F(r['cell'][1]); op = bool(r['cell'][2])
        m = model(p, q, lam, mu, op, cache=cache)
        lb = vc.check_dual(m, r['y'])
        out[(lam, mu, op)] = lb
    return out

# ---------- finite combinatorial lemma check: profile (a,b)=(1,2) ----
def prof1_max_K_bound(rho):
    """Abstract bound: every semigroup with q=3, profile (a,b)=(1,2)
    (p=(2,2)), rho in {1,2}, m>25 satisfies
        C = 16 + eta2 - 3 eta3,  eta2 = 1 - A,
        eta3 <= A + B1 + B2 + C11 + C12 + C22 + D
    with A=[2u+rho>=m], D=[3u+rho<m], B_j=[u+v_j+rho<m],
    C_ij=[v_i+v_j+rho<0].  Enumerating all sign patterns of the two
    level-2 offsets (negative values in {-rho,..,-1} or positive) and
    the feasible (A,D) pairs (A=>~D) bounds K=3 eta3 - eta2."""
    vals = [-v for v in range(1, rho + 1)]  # possible negative offsets
    best = None
    for v1 in ['pos'] + vals:
        for v2 in ['pos'] + vals:
            if v1 != 'pos' and v2 != 'pos' and v1 == v2:
                continue  # distinct residues mod m, |v|<m
            def C(x, y):
                if x == 'pos' or y == 'pos':
                    return 0
                return 1 if x + y + rho < 0 else 0
            Csum = C(v1, v1) + C(v1, v2) + C(v2, v2)
            # B_j: 1 if v_j negative (forced); if positive we take the
            # worst case 1 for the upper bound.
            B1 = 1; B2 = 1
            for A in (0, 1):
                for D in (0, 1):
                    if A == 1 and D == 1:
                        continue  # 2u+rho>=m => 3u+rho = u+(2u+rho) > m
                    cand = A + B1 + B2 + Csum + D
                    eta2 = 1 - A
                    K = 3 * cand - eta2
                    if best is None or K > best[0]:
                        best = (K, (v1, v2, A, D, cand, eta2))
    return best

# ---------- finite combinatorial lemma check: profile (a,b)=(0,3) ----
def prof2_f_rho(rho):
    """Abstract bound: for q=3, profile (a,b)=(0,3) (p=(1,3)), eta2=0,
    C=12-3 eta3, and eta3 <= #{distinct pair sums v_i+v_j < -rho}; every
    such pair uses two negative offsets from {-rho,..,-1} (distinct
    integers).  Max over subsets of size <=3."""
    vals = [-v for v in range(1, rho + 1)]
    best = 0; arg = None
    for k in range(1, min(3, len(vals)) + 1):
        for S in combinations(vals, k):
            sums = set()
            for x, y in combinations_with_replacement(S, 2):
                if x + y + rho < 0:
                    sums.add(x + y)
            if len(sums) > best:
                best = len(sums); arg = S
    return best, arg

def main():
    res, total = vc.verify()
    print('cellwise records re-verified:', total)
    print('cellwise sha256:', hashlib.sha256(open(vc.CERT, 'rb').read()).hexdigest())

    # --- cell LB table for q=3 ---
    L = {}
    for (p1, p2) in [(4, 0), (3, 1), (2, 2), (1, 3)]:
        a, b = p1 - 1, p2
        lbs = cell_lbs_for(3, a, b)
        L[(p1, p2)] = lbs
        print('q=3 profile', (p1, p2), 'a,b=', (a, b), 'cell LBs:',
              [(str(k[0]), str(k[1]), k[2], str(v)) for k, v in sorted(lbs.items())])

    # --- Assembly profile (4,0): C >= 0 all alpha => W0 = C+rho >= 0 ---
    for (k, v) in L[(4, 0)].items():
        assert v >= 0, ('prof (4,0) cell lb <0', k, v)

    # --- Assembly profile (3,1): point alpha=0 LB>=5; alpha>0 LB>=2 ---
    for (k, v) in L[(3, 1)].items():
        if k == (F(0), F(0), False):
            assert v >= 5, ('prof (3,1) point0', v)
        else:
            assert v >= 2, ('prof (3,1) other', k, v)

    # --- Assembly profile (2,2): point0 LB>=7; other cells LB>=-2 ---
    for (k, v) in L[(2, 2)].items():
        if k == (F(0), F(0), False):
            assert v >= 7, ('prof (2,2) point0', v)
        else:
            assert v >= -2, ('prof (2,2) other', k, v)

    # --- Assembly profile (1,3): point0 LB>=12; other cells LB>=-6 ---
    for (k, v) in L[(1, 3)].items():
        if k == (F(0), F(0), False):
            assert v >= 12, ('prof (1,3) point0', v)
        else:
            assert v >= -6, ('prof (1,3) other', k, v)

    # --- combinatorial checks ---
    print('prof (2,2) abstract K bounds:')
    for rho in (1, 2):
        K, arg = prof1_max_K_bound(rho)
        Cmin = 16 - K
        print('  rho=', rho, 'maxK=', K, 'arg=', arg, '=> C>=', Cmin,
              '=> W0=C+rho>=', Cmin + rho)
        assert Cmin + rho >= 1
    print('prof (1,3) combinatorial f_rho:')
    for rho in range(1, 7):
        f, arg = prof2_f_rho(rho)
        Cmin = 12 - 3 * f
        print('  rho=', rho, 'f_rho=', f, 'arg=', arg, '=> C>=', Cmin,
              '=> W0>=', Cmin + rho)
        assert Cmin + rho >= 1

    # --- witness checks ---
    witnesses = {
        (3, 1): (13, 1, [1, 1, 2], [7, 9, -1]),
        (2, 2): (13, 3, [1, 2, 2], [6, -3, -2]),
        (1, 3): (13, 7, [2, 2, 2], [-7, -5, -4]),
        (4, 0): (180, 0, [1, 1, 1], [10, 23, 57]),
    }
    expected = {(4, 0): 0, (3, 1): 3, (2, 2): 1, (1, 3): 1}
    for prof, (m, rho, lev, offs) in witnesses.items():
        r = evaluate_rho(m, rho, lev, offs, 3)
        assert r['valid'] and r['q'] == 3 and r['rho'] == rho
        assert r['profile'] == prof and r['n'] == 4
        assert r['W0'] == expected[prof], (prof, r['W0'], expected[prof])
        print('witness', prof, 'm=', m, 'rho=', rho, 'u=', offs,
              '|L|=', r['L'], 'd_3=', r['dq'], 'p_3=', r['pq'], 'W0=', r['W0'], 'OK')

    # --- summary of the proved theorem ---
    print('PROVED: q=3, n=4 exact minima W0: (4,0)->0, (3,1)->3, (2,2)->1, (1,3)->1')
    print('Q3 N4 ALL-PROFILES VERIFICATION PASSED')

if __name__ == '__main__':
    main()
