#!/usr/bin/env python3
"""Exact checks on numerical semigroups:
1. e*vm(G(S)) >= 2*|X cap D| for all enumerated Kunz boxes (C++ ints).
2. Fractional matching bound on two explicit semigroups, exact Fraction certificates.
3. Near-miss wild divset-model example (n+1 vs e tame margin).
"""
import sys, os, subprocess, re
sys.path.insert(0, os.path.dirname(__file__))
from fractions import Fraction
from lib import *

def run_boxes(binary):
    boxes = []
    # (mode, q, max_m): mode 1 special (rho=0, k_{m-1}=q), mode 0 general depth q
    for q, maxm in [(2, 15), (3, 15), (4, 15), (5, 12), (6, 12)]:
        boxes.append((1, q, maxm))
    for q, maxm in [(2, 15), (3, 12), (4, 12), (5, 11), (6, 10)]:
        boxes.append((0, q, maxm))
    for mode, q, maxm in boxes:
        total = bad = eq = 0
        min_marg = None
        for m in range(3, maxm + 1):
            out = subprocess.check_output([binary, str(m), str(q), str(mode)], text=True)
            line = [l for l in out.splitlines() if l.startswith('DONE')][-1]
            t = int(re.search(r'total (\d+)', line).group(1))
            b = int(re.search(r'bad (\d+)', line).group(1))
            e = int(re.search(r'eq (\d+)', line).group(1))
            mm = int(re.search(r'best_marg (-?\d+)', line).group(1))
            assert b == 0, (mode, m, q, line)
            assert mm >= 0, (mode, m, q, line)
            total += t; bad += b; eq += e
            min_marg = mm if min_marg is None or mm < min_marg else min_marg
        tag = 'SPECIAL' if mode == 1 else 'GENERAL'
        print(f'{tag} q={q} m<= {maxm}: total={total} bad={bad} eq={eq} min_margin={min_marg}')
        assert bad == 0 and min_marg >= 0
    return True

def check_examples():
    # Example A: special rho=0, q=4, all edges normal; fractional bound beats integral and is exact.
    A = semigroup_graph_invariants([19, 21, 22, 29])
    assert (A['m'], A['c'], A['q'], A['rho'], A['e'], A['D']) == (19, 76, 4, 0, 4, 15)
    assert A['vm'] == 10
    assert A['frac_tau_bound'] == A['tau'] == 26
    assert A['int_tau_bound'] == 25
    assert A['W'] == 44
    assert A['e'] * A['vm'] - 2 * A['D'] >= 0
    # verify all edges are normal for rho=0 directly
    assert all(A['delta'](a) + A['delta'](b) >= A['q'] for (a, b) in A['edges'])
    intW = A['e'] * A['int_tau_bound'] - A['D'] * A['q']
    fracW = A['e'] * A['frac_tau_bound'] - A['D'] * A['q']
    assert intW == 40 and fracW == 44
    print('EXAMPLE_A <19,21,22,29>: m=19 c=76 q=4 rho=0 e=4 D=15 |V|=15 |E|=32 loops=3')
    print('  vm=10 tau=26 tau_int_lb=25 tau_frac_lb=26; W=44 int_W_lb=', intW,
          'frac_W_lb=', fracW, 'e*vm-2D=', A['e'] * A['vm'] - 2 * A['D'])

    # Example B: general rho>0, weak edges present; fractional tau/W lower bounds strictly improve.
    B = semigroup_graph_invariants([13, 18, 22, 23, 33])
    assert (B['m'], B['c'], B['q'], B['rho'], B['e'], B['D']) == (13, 61, 5, 4, 5, 8)
    assert B['vm'] == 6 and B['tau'] == 22 and B['W'] == 74
    assert B['int_tau_bound'] == 18 and B['frac_tau_bound'] == Fraction(39, 2)
    intWB = B['e'] * B['int_tau_bound'] - B['D'] * B['q']
    fracWB = B['e'] * B['frac_tau_bound'] - B['D'] * B['q']
    assert intWB == 50 and fracWB == Fraction(115, 2)
    assert B['e'] * B['vm'] - 2 * B['D'] >= 0
    print('EXAMPLE_B <13,18,22,23,33>: m=13 c=61 q=5 rho=4 e=5 D=8 |V|=9 |E|=12 loops=0')
    print('  vm=6 tau=22 tau_int_lb=18 tau_frac_lb=39/2; W=74 int_W_lb=', intWB,
          'frac_W_lb=', fracWB, 'e*vm-2D=', B['e'] * B['vm'] - 2 * B['D'])

    # Near-miss S = <14,22,23> U [56,inf): Apéry set w[r] for r=0..13.
    w = [0, 57, 44, 45, 46, 61, 62, 63, 22, 23, 66, 67, 68, 69]
    m = 14; c = 56; q = 4
    # validate Apéry/Kunz closure: w_i+w_j >= w_{(i+j) mod m} (and all nonzero w_r >=m, residues distinct)
    assert all(w[r] > 0 and w[r] % m == r for r in range(1, m))
    assert all(w[r] >= m for r in range(1, m))
    for i in range(1, m):
        for j in range(1, m):
            r = (i + j) % m
            if r != 0:
                assert w[r] <= w[i] + w[j], (i, j, r)
    X = set(w[1:])
    Dvals = set(a for a in X if any(a - b in X for b in X if b < a))
    e = 1 + len(X) - len(Dvals)
    # graph G(S)
    edges = set(); V = set(); loops = set()
    for a in sorted(X):
        for b in sorted(X):
            if b < a: continue
            if a + b in X:
                edges.add((a, b)); V.add(a); V.add(b)
                if a == b: loops.add(a)
    vm = vm_integral_from_graph(V, edges, loops)
    assert (e, len(Dvals), len(V), vm) == (7, 7, 5, 4)
    assert (3 * vm - 2 * len(Dvals)) == -2  # reduced divset model n=2 fails (n+1)-tameness
    assert e * vm - 2 * len(Dvals) == 14   # e-tameness holds with actual |P|=7
    Wval = e * sum(1 for s in range(c) if s == 0 or s % m == 0 or s >= w[s % m]) - c
    assert Wval == 35
    print('NEAR_MISS <14,22,23> U [56,inf): e=7 D=7 |V|=5 vm=4; (n+1=3) tame margin=-2 but e-tame margin=14; W=35')
    print('SEMIGROUP CHECKS PASSED')

if __name__ == '__main__':
    if len(sys.argv) < 2:
        raise SystemExit('usage: check_semigroups.py /path/to/semigroup_tame_kunz')
    run_boxes(sys.argv[1])
    check_examples()
