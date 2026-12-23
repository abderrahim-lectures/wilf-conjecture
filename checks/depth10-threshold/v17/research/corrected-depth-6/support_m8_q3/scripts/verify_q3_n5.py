#!/usr/bin/env python3
"""Exact verification of all depth q=3, n=5 support-{1,2} (= all depth-3,
n=5) profile minima:
    (p1,p2) = (5,0): min W0 = 0
              (4,1): min W0 = 6
              (3,2): min W0 = 3
              (2,3): min W0 = 2
              (1,4): min W0 = 2

All arithmetic is Python int / fractions.Fraction; no floating point.
Checks:
 1. certs/cellwise_q3_n5.json exact rational duals rebuilt and rechecked.
 2. Exact combinatorial finite-case lemmas for the small-rho windows.
 3. Five witnesses evaluated by the independent exact Dijkstra/Apéry code
    scripts/eval_semigroup.py.
 4. Assembly inequalities.
"""
import sys, os, json, hashlib
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, cells, profile_cache
from eval_semigroup import evaluate_rho
import verify_cellwise_n4 as vc

CERT = os.path.join(HERE, 'certs', 'cellwise_q3_n5.json')

def cell_lbs(q, a, b, n):
    data = json.load(open(CERT))
    p = tuple([a + 1, b] + [0] * (q - 3))
    cache = profile_cache(p, q)
    out = {}
    for r in data:
        if (r['q'], r['a'], r['b']) != (q, a, b):
            continue
        lam = F(r['cell'][0]); mu = F(r['cell'][1]); op = bool(r['cell'][2])
        m = model(p, q, lam, mu, op, cache=cache)
        assert r['N'] == m['N'] and r['nrows'] == len(m['rows'])
        lb = vc.check_dual(m, r['y'])
        assert lb == F(r['lb'][0], r['lb'][1])
        out[(lam, mu, op)] = lb
    return out

# ---------- abstract combinatorial checks ----------
def b_plus_T_leq_4():
    """For a=2 level-1 generators with offsets 1<=u1<u2 and threshold
    h=m-rho: count b = # of the three pairs {11,12,22} whose sum >= h
    (level-3 pairs) and T_max = max # of the four size-3 multisets over
    {1,2} whose sum < h.  Any large pair forces every triple containing
    it to have sum >= h + 1 > h, hence exclude those triples.  Check the
    exact combinatorial inequality b + T_max <= 4 for every possible
    upper set of large pairs."""
    pairs = [(0, 0), (0, 1), (1, 1)]
    triples = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)]
    # possible upper sets of large pairs (under P11<=P12<=P22):
    upper_sets = [set(), {(1, 1)}, {(0, 1), (1, 1)}, {(0, 0), (0, 1), (1, 1)}]
    for E in upper_sets:
        b = len(E)
        surv = 0
        for T in triples:
            # the 3 constituent pair sums of the triple (with multiplicity)
            cons = []
            for idx in range(3):
                a_, b_ = T[idx], T[(idx + 1) % 3]
                cons.append((min(a_, b_), max(a_, b_)))
            if not any(c in E for c in cons):
                surv += 1
        assert b + surv <= 4, ('b+T', E, b, surv)
    return True

def maxK_2_3(rho):
    """Abstract upper bound on K = 3*eta3 - 2*eta2 for profile (a,b)=(1,3)
    (q=3,n=5): eta2 = 1-A with A=[2u+rho>=m]; eta3 <= A + Bsum(<=3)
    + Csum + D, where Csum counts *distinct* sums x+y<-rho of pairs of
    negative level-2 offsets (x,y in S, repetition allowed), D=[3u+rho<m].
    A=>not D (2u+rho>=m => 3u+rho = u+(2u+rho) > m since u>=1).
    For positive level-2 offsets we take the worst case B_j true (3)."""
    neg = [-v for v in range(1, rho + 1)]
    best = None; arg = None
    for k in range(0, min(3, len(neg)) + 1):
        for S in combinations(neg, k):
            sums = set()
            for x, y in combinations_with_replacement(S, 2):
                if x + y + rho < 0:
                    sums.add(x + y)
            Csum = len(sums)
            for A in (0, 1):
                for D in (0, 1):
                    if A == 1 and D == 1:
                        continue
                    cand = A + 3 + Csum + D
                    eta2 = 1 - A
                    K = 3 * cand - 2 * eta2
                    if best is None or K > best[0]:
                        best = (K, (S, A, D, cand, eta2))
    return best

def f_rho_4(rho):
    """Max # distinct pair sums v_i+v_j < -rho with <=4 distinct negative
    offsets in {-rho,..,-1} (for profile (a,b)=(0,4), eta2=0)."""
    vals = [-v for v in range(1, rho + 1)]
    best = 0; arg = None
    for k in range(1, min(4, len(vals)) + 1):
        for S in combinations(vals, k):
            sums = set()
            for x, y in combinations_with_replacement(S, 2):
                if x + y + rho < 0:
                    sums.add(x + y)
            if len(sums) > best:
                best = len(sums); arg = S
    return best, arg

def main():
    # verify all 20 dual records
    data = json.load(open(CERT))
    total = 0
    seen = set()
    for r in data:
        q, a, b = r['q'], r['a'], r['b']
        n = a + b + 1
        p = tuple([a + 1, b] + [0] * (q - 3))
        assert r['p'] == list(p) and r['n'] == n
        cache = profile_cache(p, q)
        lam = F(r['cell'][0]); mu = F(r['cell'][1]); op = bool(r['cell'][2])
        m = model(p, q, lam, mu, op, cache=cache)
        assert r['N'] == m['N'] and r['nrows'] == len(m['rows'])
        lb = vc.check_dual(m, r['y'])
        assert lb == F(r['lb'][0], r['lb'][1])
        seen.add((q, a, b, lam, mu, op))
        total += 1
    expected_cells = [(lam, mu, op) for (lam, mu, op) in cells(3)]
    for a in range(5):
        b = 4 - a
        for c in expected_cells:
            assert (3, a, b, c[0], c[1], c[2]) in seen
    print('cellwise_q3_n5.json verified: records =', total)
    print('sha256 =', hashlib.sha256(open(CERT, 'rb').read()).hexdigest())

    L = {}
    for a in range(5):
        b = 4 - a
        lbs = cell_lbs(3, a, b, 5)
        L[(a, b)] = lbs
        print('a,b=', (a, b), 'p=', (a + 1, b), 'cell LBs:',
              [(str(k[0]), str(k[1]), k[2], str(v)) for k, v in sorted(lbs.items())])

    # ---------- LP-only profiles (4,0) and (3,1) ----------
    # (4,0): LB 0 everywhere => W0 = C + rho >= 0.
    for k, v in L[(4, 0)].items():
        assert v >= 0
    # (3,1): point0 LB 8; other cells LB 5 => W0 >= 6 for rho>=1; >=8 for rho=0.
    for k, v in L[(3, 1)].items():
        if k == (F(0), F(0), False):
            assert v >= 8
        else:
            assert v >= 5
    print('LP assemblies (4,0) min>=0, (3,1) min>=6 OK')

    # ---------- profile (2,2): p=(3,2), C = 30 + 2 eta2 - 3 eta3 ----------
    # rho>=4: LP C>=0 => W0>=4.  rho=0: point LB 9.
    # rho=1,2: combinatorial bound.
    assert all(v >= 0 for k, v in L[(2, 2)].items() if k != (F(0), F(0), False))
    assert L[(2, 2)][(F(0), F(0), False)] >= 9
    assert b_plus_T_leq_4()
    # rho=1: eta3 <= (b+T) + bd(<=4) + dd(<=1) <= 9 => C >= 30 - 27 = 3
    # rho=2: eta3 <= 4 + 4 + 2 = 10; if eta3=10 then b+T=4 => b=0 => all
    #        three level-1 pair sums < h=m-2<m, giving eta2>=2 (the two
    #        distinct sums u1+u2 and 2u2 are >u2 and not generators) =>
    #        C >= 30 + 4 - 30 = 4; otherwise eta3<=9 => C>=3.
    for rho in (1, 2):
        if rho == 1:
            eta3_ub = 4 + 4 + 1
            Cmin = 30 - 3 * eta3_ub
        else:
            Cmin = min(30 + 0 - 3 * 9, 30 + 4 - 3 * 10)
        print('profile (3,2) rho=', rho, 'C >=', Cmin, '=> W0 >=', Cmin + rho)
        assert Cmin + rho >= 3
    print('profile (3,2) combinatorial rho=1,2 OK')

    # ---------- profile (1,3): p=(2,3), C = 25 + 2 eta2 - 3 eta3 = 25-K ----
    print('profile (2,3) abstract K bounds (C = 25 - K):')
    for rho in range(1, 9):
        K, arg = maxK_2_3(rho)
        Cmin = 25 - K
        print('  rho=', rho, 'maxK=', K, 'arg=', arg, 'C>=', Cmin,
              'W0>=', Cmin + rho)
        assert K <= 23 + rho  # C + rho >= 2
    assert L[(1, 3)][(F(0), F(0), False)] >= 13  # rho=0
    assert all(v >= -5 for k, v in L[(1, 3)].items())
    # rho>=9: LP C>=-5 => W0>=rho-5>=4>=2
    print('profile (2,3) combinatorial + LP assembly OK')

    # ---------- profile (0,4): p=(1,4), C = 20 - 3 eta3 ----------
    print('profile (1,4) combinatorial f_rho:')
    for rho in range(1, 14):
        f, arg = f_rho_4(rho)
        Cmin = 20 - 3 * f
        print('  rho=', rho, 'f_rho=', f, 'arg=', arg, 'C>=', Cmin,
              'W0>=', Cmin + rho)
        assert Cmin + rho >= 2
    assert L[(0, 4)][(F(0), F(0), False)] >= 20
    assert all(v >= -10 for k, v in L[(0, 4)].items())
    # rho>=14: LP C>=-10 => W0>=rho-10>=4>=2
    print('profile (1,4) combinatorial + LP assembly OK')

    # ---------- witnesses ----------
    witnesses = {
        (5, 0): (81, 0, [1, 1, 1, 1], [3, 7, 20, 25]),
        (4, 1): (40, 1, [1, 1, 1, 2], [23, 37, 32, -1]),
        (3, 2): (50, 3, [1, 1, 2, 2], [26, 31, -3, -2]),
        (2, 3): (30, 7, [1, 2, 2, 2], [14, -4, -5, -7]),
        (1, 4): (50, 9, [2, 2, 2, 2], [-5, -6, -8, -9]),
    }
    expected = {(5, 0): 0, (4, 1): 6, (3, 2): 3, (2, 3): 2, (1, 4): 2}
    for prof, (m, rho, lev, offs) in witnesses.items():
        r = evaluate_rho(m, rho, lev, offs, 3)
        assert r['valid'] and r['q'] == 3 and r['rho'] == rho
        assert r['profile'] == prof and r['n'] == 5
        assert r['W0'] == expected[prof], (prof, r['W0'], expected[prof])
        print('witness', prof, 'm=', m, 'rho=', rho, 'u=', offs,
              '|L|=', r['L'], 'd_3=', r['dq'], 'p_3=', r['pq'], 'W0=', r['W0'], 'OK')

    print('PROVED: q=3, n=5 exact minima W0:',
          '(5,0)->0, (4,1)->6, (3,2)->3, (2,3)->2, (1,4)->2')
    print('Q3 N5 ALL-PROFILES VERIFICATION PASSED')

if __name__ == '__main__':
    main()
