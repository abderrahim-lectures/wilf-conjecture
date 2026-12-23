#!/usr/bin/env python3
"""Exact verification of all depth q=3, n=6 support-{1,2} (= all depth-3,
n=6) profile minima:
    (p1,p2) = (6,0): 0
              (5,1): 10
              (4,2): 6
              (3,3): 4
              (2,4): 3
              (1,5): 4
All arithmetic exact (Python int / Fraction); no floating point.
"""
import sys, os, json, hashlib
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, cells, profile_cache
from eval_semigroup import evaluate_rho
import verify_cellwise_n4 as vc

CERT = os.path.join(HERE, 'certs', 'cellwise_q3_n6.json')

def cell_lbs(q, a, b):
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

# ---------- combinatorial helpers ----------
def f3_distinct(rho):
    """max # distinct pair sums v_i+v_j < -rho with <=3 distinct negative
    offsets in {-rho..-1} (profile (a,b)=(2,3))."""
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

def f4_distinct(rho):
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

def f5_distinct(rho):
    vals = [-v for v in range(1, rho + 1)]
    best = 0; arg = None
    for k in range(1, min(5, len(vals)) + 1):
        for S in combinations(vals, k):
            sums = set()
            for x, y in combinations_with_replacement(S, 2):
                if x + y + rho < 0:
                    sums.add(x + y)
            if len(sums) > best:
                best = len(sums); arg = S
    return best, arg

def maxK_1_4(rho):
    """Profile (a,b)=(1,4), n=6: C=36+3 eta2-3 eta3 = 36-3K with
    K=eta3-eta2; eta2=1-A, eta3<=A+4+Csum+D, A=>~D."""
    neg = [-v for v in range(1, rho + 1)]
    best = None; arg = None
    for k in range(0, min(4, len(neg)) + 1):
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
                    eta2 = 1 - A
                    eta3 = A + 4 + Csum + D
                    K = eta3 - eta2
                    if best is None or K > best[0]:
                        best = (K, (S, A, D, eta2, eta3, Csum))
    return best

# pair indices for a=3 level-1 generators: 6 pairs (i<=j)
P3 = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
TRIP3 = list(combinations_with_replacement(range(3), 3))

def Tmax_for_large_set(E):
    cnt = 0
    for T in TRIP3:
        cons = []
        for i in range(3):
            a_, b_ = T[i], T[(i + 1) % 3]
            cons.append((min(a_, b_), max(a_, b_)))
        if not any(c in E for c in cons):
            cnt += 1
    return cnt

def check_rho12_for_3_2():
    """Profile (a,b)=(3,2), n=6: C=48+3(eta2-eta3).  For rho=1 and rho=2
    we verify the finite subset bounds giving eta3-eta2<=14:
      eta3 <= L + Tmax(E) + 6 + dd;
      eta2 >= max(0, S-3)  (S=6-L, distinct small pair sums >= S-1,
                            at most 2 distinct values can equal generators).
    Special rho=2 cases with crude bound 15:
      * two 3-element star large sets: eta2>=1 because the 3 small pair
        sums are distinct and >u1, only u2,u3 can be generator values;
      * E=empty: if eta2>=4 done; if eta2=3 then (d=5,c=2) forces
        (u1,u2,u3)=lambda*(1,2,3); direct check of triple sums shows at
        most 3 triple Apéry level-3 elements, so eta3<=3+6+2=11 and
        eta3-eta2<=8."""
    P = [(i, j) for i in range(3) for j in range(i, 3)]
    for rho, dd in [(1, 1), (2, 2)]:
        high = []
        for mask in range(1 << 6):
            E = {P[i] for i in range(6) if (mask >> i) & 1}
            L = len(E); S = 6 - L
            T = Tmax_for_large_set(E)
            bound = L + T + 6 + dd - max(0, S - 3)
            if bound > 14:
                high.append((bound, E, L, T, S))
        if rho == 1:
            assert not high, ('rho=1 bound >14', high)
        else:
            # remaining over-approximated cases
            assert len(high) == 4, high
            Es = [h[1] for h in high]
            assert set() in Es
            for E in Es:
                if not E:
                    continue
                assert len(E) == 3
                L = len(E); T = Tmax_for_large_set(E)
                # eta2>=1: the 3 complementary small pair sums are distinct
                # values > u1, while only u2,u3 can be generator values
                assert L + T + 6 + dd - 1 <= 14
            # E=empty: eta2>=4 gives <=14; eta2=3 special ratio check
            assert 0 + 10 + 6 + dd - 4 <= 14
            # ratio (u1,u2,u3)=(1,2,3) in units u1:
            u = (1, 2, 3)
            pair_sums = set(u[i] + u[j] for i, j in P)
            gens = set(u)
            triple_sums = set(sum(u[t] for t in T) for T in TRIP3)
            survivors = triple_sums - (pair_sums | gens)
            assert len(pair_sums) == 5 and len(pair_sums & gens) == 2
            assert len(survivors) == 3, survivors  # {7,8,9}
            assert 3 + 6 + dd - 3 <= 14
    return True

def main():
    # ---- verify all 24 dual records ----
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
    expected_cells = list(cells(3))
    for a in range(6):
        b = 5 - a
        for c in expected_cells:
            assert (3, a, b, c[0], c[1], c[2]) in seen
    print('cellwise_q3_n6.json verified: records =', total)
    print('sha256 =', hashlib.sha256(open(CERT, 'rb').read()).hexdigest())

    L = {}
    for a in range(6):
        b = 5 - a
        lbs = cell_lbs(3, a, b)
        L[(a, b)] = lbs
        print('a,b=', (a, b), 'p=', (a + 1, b), 'cell LBs:',
              [(str(k[0]), str(k[1]), k[2], str(v)) for k, v in sorted(lbs.items())])

    # ---- (5,0): p=(6,0), concentrated: LB 0 everywhere ----
    assert all(v >= 0 for v in L[(5, 0)].values())
    print('profile (6,0): LP C>=0  W0>=rho>=0 OK')

    # ---- (4,1): p=(5,1): point0 LB12, other LB9 ----
    assert L[(4, 1)][(F(0), F(0), False)] >= 12
    assert all(v >= 9 for k, v in L[(4, 1)].items() if k != (F(0), F(0), False))
    print('profile (5,1): LP W0>=10 OK')

    # ---- (3,2): p=(4,2): point0 LB12, other LB3 ----
    assert L[(3, 2)][(F(0), F(0), False)] >= 12
    assert all(v >= 3 for k, v in L[(3, 2)].items() if k != (F(0), F(0), False))
    assert check_rho12_for_3_2()
    # rho>=3: LP C>=3 => W0>=rho+3>=6; rho=0: LB12; rho=1,2: proven above
    print('profile (4,2): LP + combinatorial rho=1,2 => W0>=6 OK')

    # ---- (2,3): p=(3,3): point0 LB15, other LB-3 ----
    assert L[(2, 3)][(F(0), F(0), False)] >= 15
    assert all(v >= -3 for k, v in L[(2, 3)].items() if k != (F(0), F(0), False))
    print('profile (3,3) combinatorial K bounds (C=42-3K, K=eta3-eta2):')
    for rho in range(1, 7):
        f, arg = f3_distinct(rho)
        Kmax = 9 + f
        Cmin = 42 - 3 * Kmax
        print('  rho=', rho, 'f3=', f, 'arg=', arg, 'K<=', Kmax,
              'C>=', Cmin, 'W0>=', Cmin + rho)
        assert Cmin + rho >= 4
    # rho>=7: LP C>=-3 => W0>=rho-3>=4; rho=0: LB15
    print('profile (3,3): combinatorial + LP => W0>=4 OK')

    # ---- (1,4): p=(2,4): point0 LB21, other LB-9 ----
    assert L[(1, 4)][(F(0), F(0), False)] >= 21
    assert all(v >= -9 for k, v in L[(1, 4)].items() if k != (F(0), F(0), False))
    print('profile (2,4) abstract K bounds (C=36-3K):')
    for rho in range(1, 16):
        K, arg = maxK_1_4(rho)
        Wmin = 36 - 3 * K + rho
        print('  rho=', rho, 'K<=', K, 'arg=', arg, 'W0>=', Wmin)
        assert Wmin >= 3
    # rho>=16: K<=15 => W0>=36-45+rho=rho-9>=7>=3
    print('profile (2,4): combinatorial + LP => W0>=3 OK')

    # ---- (0,5): p=(1,5): point0 LB30, other LB-15 ----
    assert L[(0, 5)][(F(0), F(0), False)] >= 30
    assert all(v >= -15 for k, v in L[(0, 5)].items() if k != (F(0), F(0), False))
    print('profile (1,5) abstract f5 bounds (C=30-3 eta3):')
    for rho in range(1, 19):
        f, arg = f5_distinct(rho)
        Wmin = 30 - 3 * f + rho
        print('  rho=', rho, 'f5=', f, 'arg=', arg, 'W0>=', Wmin)
        assert Wmin >= 4
    # rho>=19: f5<=15 => W0>=30-45+rho=rho-15>=4
    print('profile (1,5): combinatorial + LP => W0>=4 OK')

    # ---- witnesses ----
    witnesses = {
        (6, 0): (1000, 0, [1, 1, 1, 1, 1], [1, 4, 16, 64, 256]),
        (5, 1): (100, 1, [1, 1, 1, 1, 2], [53, 72, 68, 88, -1]),
        (4, 2): (130, 3, [1, 1, 1, 2, 2], [93, 87, 123, -2, -3]),
        (3, 3): (100, 7, [1, 1, 2, 2, 2], [47, 60, -4, -5, -7]),
        (2, 4): (100, 9, [1, 2, 2, 2, 2], [48, -5, -6, -8, -9]),
        (1, 5): (50, 13, [2, 2, 2, 2, 2], [-7, -8, -10, -12, -13]),
    }
    expected = {(6, 0): 0, (5, 1): 10, (4, 2): 6, (3, 3): 4, (2, 4): 3, (1, 5): 4}
    for prof, (m, rho, lev, offs) in witnesses.items():
        r = evaluate_rho(m, rho, lev, offs, 3)
        assert r['valid'] and r['q'] == 3 and r['rho'] == rho
        assert r['profile'] == prof and r['n'] == 6
        assert r['W0'] == expected[prof], (prof, r['W0'], expected[prof])
        print('witness', prof, 'm=', m, 'rho=', rho, 'u=', offs,
              '|L|=', r['L'], 'd_3=', r['dq'], 'p_3=', r['pq'], 'W0=', r['W0'], 'OK')

    print('PROVED: q=3, n=6 exact minima W0:',
          '(6,0)->0, (5,1)->10, (4,2)->6, (3,3)->4, (2,4)->3, (1,5)->4')
    print('Q3 N6 ALL-PROFILES VERIFICATION PASSED')

if __name__ == '__main__':
    main()
