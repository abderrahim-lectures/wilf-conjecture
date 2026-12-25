#!/usr/bin/env python3
"""Exact verifier for matching-theoretic results and data integrity.

All arithmetic used in assertions is integer or Fraction arithmetic.
networkx max_weight_matching is an exact integer-weight combinatorial routine;
its returned matchings are also checked directly.  No floating point appears
in any assertion.
"""
import sys, os, json, hashlib, math, itertools
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ritlib as R

def check_box_family():
    n = 0
    for a, b, c in itertools.product(range(0, 4), repeat=3):
        if a + b + c == 0: continue
        X = R.box(a, b, c)
        assert R.is_divset(X)
        m = len(X); k = sum(1 for d in (a, b, c) if d > 0)
        assert R.n1(X) == k and R.Dcount(X) == m - 1 - k
        V, loops, edges = R.graph_data(X)
        q = (a, b, c)
        assert V == set(X) - {(0, 0, 0), q}
        assert len(V) == m - 2
        # explicit complement matching / loops to q covers all V
        covered = set()
        for u in V:
            v = (q[0]-u[0], q[1]-u[1], q[2]-u[2])
            assert v in X
            if u == v:
                assert (2*u[0], 2*u[1], 2*u[2]) in X
                covered.add(u)
            else:
                assert u != v and v in V and (u, v) in edges or (v, u) in edges
                covered.add(u); covered.add(v)
        assert covered == V
        vm = R.vm_exact(X)
        assert vm == m - 2 == len(V)
        margin = (k + 1) * vm - 2 * R.Dcount(X)
        if k == 1: assert margin == 0
        elif k == 2: assert margin == m
        elif k == 3: assert margin == 2 * m
        n += 1
    return n

def check_simplex_family():
    for D in range(2, 10):
        X = R.simplex(D)
        assert R.is_divset(X)
        m, Dc, Vn, Ln, vm_formula = R.simplex_formula(D)
        V, loops, edges = R.graph_data(X)
        assert len(X) == m and R.Dcount(X) == Dc
        assert R.n1(X) == 3 if D >= 1 else True
        assert len(V) == Vn and len(loops) == Ln
        assert len(R.corners(X)) == math.comb(D + 2, 2)
        vm = R.vm_exact(X)
        assert vm == vm_formula, (D, vm, vm_formula)
        if D <= 4:
            assert vm == R.vm_dp(X)  # independent subset-DP cross-check
    # formula assertions for larger D
    for D in range(2, 41):
        m, Dc, Vn, Ln, vm = R.simplex_formula(D)
        assert Dc == m - 4 and Vn == math.comb(D + 2, 3) - 1
        h = D // 2
        assert Ln == math.comb(h + 3, 3) - 1
        if D >= 3:
            assert vm < Fraction(Dc, 2), (D, vm, Dc)
        # ratio vm/Vn decreases below 1/2 exactly from D>=7
        assert (2 * vm < Vn) == (D >= 7), D
    # specific recorded values
    assert R.simplex_formula(3) == (20, 16, 9, 3, 6)
    assert R.simplex_formula(4) == (35, 31, 19, 9, 12)
    assert R.simplex_formula(7)[:5] == (120, 116, 83, 19, 38)
    assert 4 * 38 - 2 * 116 == -80
    return True

def book_layers_vm(q):
    """Layer greedy from the proof of the book matching theorem."""
    if q == 2: return 0
    h = (q - 1) // 2
    # looped levels 1..h, count 2s+1 at level s
    avail = {s: 2 * s + 1 for s in range(1, h + 1)}
    L = sum(avail.values())
    matched = 0
    # unlooped levels t=h+1..q-2, count 2t+1; allowed partner level <= q-1-t
    for t in range(q - 2, h, -1):  # largest t first
        cap = q - 1 - t
        need = 2 * t + 1
        take = 0
        for s in range(1, cap + 1):
            if take >= need: break
            use = min(avail[s], need - take)
            avail[s] -= use; take += use
        matched += take
    return L + matched

def check_book_family():
    for q in range(2, 121):
        X = R.book(q)
        assert R.is_divset(X)
        m, Dc, Vn, Ln, tn, vm_f, margin_f = R.book_formula(q)
        assert len(X) == m == q * q
        assert R.n1(X) == 3 and R.Dcount(X) == Dc == m - 4
        assert len(R.corners(X)) == tn == 2 * q - 1
        # exact injection proof check: residues equal all pairs of base-q digits
        seen = set()
        for i, j, k in X:
            seen.add((i + q * j + (q + 1) * k) % m)
        assert len(seen) == m
        assert R.verify_map(X, m, 1, q, q + 1)
        # layer greedy value matches the closed formula for q up to 500
        assert book_layers_vm(q) == vm_f
    for q in range(2, 501):
        m, Dc, Vn, Ln, tn, vm_f, margin_f = R.book_formula(q)
        assert book_layers_vm(q) == vm_f
        assert margin_f == (0 if q % 2 == 0 else 2)
    for q in range(2, 15):
        X = R.book(q)
        V, loops, edges = R.graph_data(X)
        m, Dc, Vn, Ln, tn, vm_f, margin_f = R.book_formula(q)
        assert len(V) == Vn and len(loops) == Ln
        vm = R.vm_exact(X)
        assert vm == vm_f
        if q <= 5:
            assert vm == R.vm_dp(X)
    # small explicit sharp members
    X4 = R.book(4)
    assert len(X4) == 16 and 4 * 6 - 2 * 12 == 0
    assert R.book_formula(3) == (9, 5, 3, 3, 5, 3, 2)
    return True

def check_slab_family():
    for r in range(2, 12):
        X = R.slab(r)
        assert R.is_divset(X)
        m, Dc, Vn, Ln, tn, vm_f, margin_f = R.slab_formula(r)
        V, loops, edges = R.graph_data(X)
        assert len(X) == m and R.n1(X) == 3 and R.Dcount(X) == Dc
        assert len(R.corners(X)) == tn
        assert len(V) == Vn and len(loops) == Ln
        vm = R.vm_exact(X)
        assert vm == vm_f
        assert 4 * vm - 2 * Dc == margin_f
        assert margin_f > 0  # tame
        delta = Vn - vm
        if r % 2 == 0: assert 2 * delta == r * r
        else: assert 2 * delta == r * r + 1
    return True

def check_two_box_family():
    rows = []
    for Rr in range(3, 10):
        X = R.two_box(Rr)
        assert R.is_divset(X)
        m = len(X)
        assert m == 3 * (Rr + 1) * (2 * Rr - 1)
        assert R.n1(X) == 3
        V, loops, edges = R.graph_data(X)
        C = R.corners(X)
        assert len(C) == 2
        assert set(C) == {(2, Rr, Rr), (Rr, 2, Rr)}
        assert len(V) == m - 3
        vm = R.vm_exact(X)
        margin = 4 * vm - 2 * R.Dcount(X)
        assert margin > 0
        delta = len(V) - vm
        rows.append((Rr, m, vm, len(V), delta, margin))
    # recorded exact values
    assert [row[4] for row in rows] == [11, 24, 53, 62, 71, 80, 89]
    assert rows[-1][4] == 89 and 89 > 2
    return rows

def check_small_counterexamples():
    tests = []
    # (1) delta > |L| at m=6
    X = frozenset([(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1)])
    assert R.is_divset(X) and R.n1(X) == 3 and len(X) == 6 and R.Dcount(X) == 2
    V, loops, edges = R.graph_data(X); vm = R.vm_exact(X)
    assert (len(V), len(loops), vm, len(V)-vm, 4*vm-2*R.Dcount(X)) == (3, 0, 2, 1, 4)
    assert len(V) - vm > len(loops)
    tests.append(('m6 delta>|L|', len(V)-vm, len(loops)))
    # (2) 2*delta > |U| and vm < |L|+|U|/2 at m=8
    X = frozenset([(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(1,0,0),(1,0,1)])
    V, loops, edges = R.graph_data(X); vm = R.vm_exact(X)
    U = len(V) - len(loops)
    assert (len(X), R.n1(X), len(V), len(loops), U, vm, len(V)-vm, 4*vm-2*R.Dcount(X)) == (8,3,4,1,3,2,2,0)
    assert 2 * (len(V) - vm) > U and 2 * vm < 2 * len(loops) + U
    tests.append(('m8 delta>|U|/2', len(V)-vm, U))
    # (3) delta > corners at m=12
    X = frozenset([(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),
                   (0,1,2),(0,1,3),(1,0,0),(1,0,1),(1,0,2),(1,0,3)])
    V, loops, edges = R.graph_data(X); vm = R.vm_exact(X); C = R.corners(X)
    assert (len(X), len(C), len(V), vm, len(V)-vm, 4*vm-2*R.Dcount(X)) == (12,2,9,6,3,8)
    assert len(V) - vm > len(C)
    tests.append(('m12 delta>corners', len(V)-vm, len(C)))
    # (4) minimal wild m=13: no injection mod 13, first injective modulus 15
    X = frozenset([(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),
                   (0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,1,0)])
    V, loops, edges = R.graph_data(X); vm = R.vm_exact(X)
    assert len(X) == 13 and R.n1(X) == 3 and R.Dcount(X) == 9
    assert len(V) == 6 and len(loops) == 2 and vm == 4
    assert 4 * vm - 2 * 9 == -2
    assert R.has_injection_small(X, 13) is None
    mp = R.has_injection_small(X, 15)
    assert mp is not None and R.verify_map(X, 15, *mp)
    assert (4 + 2) * vm - 2 * 9 == 6
    tests.append(('m13 minimal wild RITm', mp))
    # (5) B_3 refutes vm >= 2|L|
    X = R.book(3); V, loops, edges = R.graph_data(X); vm = R.vm_exact(X)
    assert len(loops) == 3 and vm == 3 < 2 * len(loops)
    tests.append(('B3 vm<2|L|', vm, len(loops)))
    # (6) Delta_7 refutes vm >= |V|/2
    X = R.simplex(7); V, loops, edges = R.graph_data(X); vm = R.vm_exact(X)
    assert (len(V), vm, 2 * vm < len(V)) == (83, 38, True)
    tests.append(('Delta7 vm<|V|/2', vm, len(V)))
    # (7) positive controls for injection
    box1 = R.box(1, 1, 1)
    assert len(box1) == 8 and R.verify_map(box1, 8, 1, 2, 4)
    assert R.has_injection_small(box1, 8) is not None
    X3 = R.book(3)
    assert R.verify_map(X3, 9, 1, 3, 4)
    chain_iso = frozenset([(0,0,0),(1,0,0),(2,0,0),(3,0,0),(0,1,0),(0,0,1)])
    assert len(chain_iso) == 6 and R.n1(chain_iso) == 3
    assert R.verify_map(chain_iso, 6, 1, 4, 5)
    Vc, Lc, Ec = R.graph_data(chain_iso); vmc = R.vm_exact(chain_iso)
    assert (len(Vc), vmc, 4 * vmc - 2 * R.Dcount(chain_iso)) == (2, 2, 4)
    return tests

def check_data_integrity():
    summary = json.load(open('data/summary_D4.json'))
    blob = open('data/wild_D4.txt', 'rb').read()
    sha = hashlib.sha256(blob).hexdigest()
    assert sha == summary['wild_D4_sha256'] == '80ebc0ca22c6207f70ca79715d601038eff37381268054de1e655d8ea0a6e98e'
    assert summary['cumulative_counts'] == {'0': 1, '1': 8, '2': 95, '3': 2497, '4': 161421} or \
           summary['cumulative_counts'] == {0: 1, 1: 8, 2: 95, 3: 2497, 4: 161421}
    assert summary['exact_max_degree_counts'] == {'0': 1, '1': 7, '2': 87, '3': 2402, '4': 158924}
    assert summary['counts_by_n1'] == {'0': 1, '1': 12, '2': 366, '3': 161042}
    assert summary['wild_by_n1'] == {'2': 27, '3': 12494}
    assert summary['k3_wild_count'] == 12494
    assert summary['k3_wild_margin_hist'] == {'-14':1,'-12':15,'-10':105,'-8':456,'-6':1400,'-4':3387,'-2':7130}
    assert summary['min_margin_by_n1'] == {'1':0,'2':-3,'3':-14}
    assert summary['min_corners_among_k3_wild'] == 6
    assert summary['min_ratio_k3'] == {'num':1,'den':2,'m':8,'D':4,'vm':2,'V':4,'corners':3,'loops':1}
    assert summary['worst_k3_margin_shape'] == {'margin':-14,'m':35,'D':31,'vm':12,'V':19,'loops':9}
    fails = summary['candidate_failure_counts_k3_Dgt0']
    assert 'two_vm_lt_V' not in fails  # vm>=V/2 holds for all k=3 D<=4 shapes
    assert fails['delta_gt_corners'] == 1985
    assert fails['delta_gt_loops'] == 22773
    assert fails['2delta_gt_unlooped'] == 20188
    assert fails['vm_lt_twice_loops'] == 50883
    # independently re-verify every wild row's invariants
    lines = blob.decode().strip().split('\n')
    assert len(lines) == 12494
    seen = set(); hist = {}
    for line in lines:
        toks = line.split()
        m, Dc, vm, marg = map(int, toks[:4])
        pts = frozenset(tuple(map(int, t.split(','))) for t in toks[4:])
        assert len(pts) == m and pts not in seen
        seen.add(pts)
        assert R.is_divset(pts) and R.n1(pts) == 3 and R.Dcount(pts) == Dc
        V, loops, edges = R.graph_data(pts)
        assert R.vm_exact(pts) == vm
        assert 4 * vm - 2 * Dc == marg < 0
        hist[str(marg)] = hist.get(str(marg), 0) + 1
    assert hist == summary['k3_wild_margin_hist']
    return True

def main():
    nb = check_box_family()
    print(f'[1] box family: {nb} boxes verified; vm=|V|=m-2; margins 0 (k=1), m (k=2), 2m (k=3)')
    check_simplex_family()
    print('[2] simplex family: exact vm formula checked D=2..9 by matching/DP; formula D=2..40; wild for D>=3')
    check_book_family()
    print('[3] book family: injection (1,q,q+1) mod q^2 q=2..120; exact vm q=2..14; layer greedy q<=500')
    check_slab_family()
    print('[4] slab S_r: exact vm formula r=2..11; deficiency ~r^2/2 while corners r+1')
    rows = check_two_box_family()
    print('[5] two-box family (exactly 2 corners): (R,m,vm,V,delta,margin) =', rows)
    tests = check_small_counterexamples()
    print('[6] counterexample/control checks:', tests)
    check_data_integrity()
    print('[7] exhaustive D<=4 data integrity and all 12494 wild-row invariants re-verified')
    print('ALL MATCHING-FAMILY AND DATA CHECKS PASSED')

if __name__ == '__main__':
    main()
