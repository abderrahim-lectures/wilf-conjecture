#!/usr/bin/env python3
"""Exact finite tests of divset graph parameters and Eliahou tameness.

Boxes: all monomial divsets with n variables and max degree <= D, for
(n,D) = (2,6), (3,3), (4,2).  Active divsets have X1 subset V, as in
Eliahou 2024 Remark 2.17.  All matching/LP assertions use integer/Fraction arithmetic.
"""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from fractions import Fraction
from collections import defaultdict
from lib import *

BOXES = [(2, 6), (3, 3), (4, 2)]
# In exact LP, scipy is used only to find a basis; lib verifies primal/dual in Fraction.

def cover_by_greedy_matching(gd):
    V = gd['V']; edges = gd['edges']; loops = gd['loops']
    used = set(); C = set()
    # loops first
    for v in sorted(loops):
        if v not in used:
            used.add(v); C.add(v)
    for u, v in sorted(e for e in edges if e[0] != e[1]):
        if u not in used and v not in used:
            used.add(u); used.add(v); C.add(u); C.add(v)
    # C is endpoints of a maximal matching, hence a vertex cover
    assert all((u in C or v in C) for (u, v) in edges)
    return C

def degrees_in_loopy_graph(V, edges):
    deg = {v: 0 for v in V}
    for v in V:
        ng = set()
        for u, w in edges:
            if u == v: ng.add(w)
            if w == v: ng.add(u)
        deg[v] = len(ng)
    return deg

def main():
    grand = dict(total=0, active=0, tame=0, wild=0, gap_all=0,
                 wild_gap=0, frac_tame_wild=0, wild_vm_le5=0,
                 wild_vm_le5_gap=0, cover_bound_checked=0)
    rescued = []
    first_wild = None
    min_margin = 10**9

    for n, Dmax in BOXES:
        ds = all_divsets(n, Dmax)
        st = defaultdict(int)
        box_min = 10**9
        for X in ds:
            st['total'] += 1
            gd = graph_from_divset(X, n)
            if gd['n1'] == 0 or gd['D'] == 0 or gd['nV1'] != gd['n1']:
                continue
            st['active'] += 1
            vm = vm_integral_from_graph(gd['V'], gd['edges'], gd['loops'])
            vmf = vm_fractional_vertex_cover(gd['V'], gd['edges'], gd['loops'])
            marg = (gd['n1'] + 1) * vm - 2 * gd['D']
            fmarg = (gd['n1'] + 1) * vmf - 2 * gd['D']
            box_min = min(box_min, marg)
            min_margin = min(min_margin, marg)
            if marg < 0:
                st['wild'] += 1
                if vmf > vm:
                    st['wild_gap'] += 1
                if fmarg >= 0:
                    st['frac_tame_wild'] += 1
                    rescued.append((marg, gd['n1'], gd['D'], vm, str(vmf),
                                    len(gd['V']), len(gd['edges']), len(gd['loops']), len(X)))
                if vm <= 5:
                    st['wild_vm_le5'] += 1
                    if vmf > vm:
                        st['wild_vm_le5_gap'] += 1
                if first_wild is None and n == 2 and Dmax == 6 and gd['D'] == 7:
                    first_wild = (gd, X)
            else:
                st['tame'] += 1
            if vmf > vm:
                st['gap_all'] += 1
            # vertex-cover degree bound check (exact lemma verification)
            C = cover_by_greedy_matching(gd)
            deg = degrees_in_loopy_graph(gd['V'], gd['edges'])
            assert gd['D'] <= sum(deg[c] for c in C)
            st['cover_bound_checked'] += 1
        print(f"BOX n={n} D<={Dmax}: total={st['total']} active={st['active']} "
              f"tame={st['tame']} wild={st['wild']} min_margin={box_min} "
              f"wild_gap={st['wild_gap']} frac_tame_wild={st['frac_tame_wild']} "
              f"gap_all={st['gap_all']} wild_vm_le5={st['wild_vm_le5']} "
              f"wild_vm_le5_gap={st['wild_vm_le5_gap']}")
        for k in grand: grand[k] += st[k]
    print('COMBINED', dict(grand), 'global_min_tame_margin', min_margin)
    assert grand['wild_vm_le5_gap'] == 0
    assert min_margin >= 0 or grand['wild'] > 0

    # Explicit wild divset: all monomials of degree <= 3 in x1,x2.
    Xwild = frozenset((i, j) for i in range(4) for j in range(4) if i + j <= 3)
    gd = graph_from_divset(Xwild, 2)
    V = gd['V']; edges = gd['edges']; loops = gd['loops']; n = gd['n1']; D = gd['D']
    vm = vm_integral_from_graph(V, edges, loops)
    opt, primal, dual = exact_fractional_matching(list(V), list(edges), list(loops))
    assert Fraction(vm) == opt == 4 and opt == 4
    assert n == 2 and D == 7 and len(V) == 5 and len(edges) == 9 and len(loops) == 2
    assert (n + 1) * vm - 2 * D == -2
    deg = degrees_in_loopy_graph(V, edges)
    # exact minimum vertex cover (brute over 5 vertices)
    Vl = list(V); mincov = None
    for mask in range(1 << len(Vl)):
        C = {Vl[i] for i in range(len(Vl)) if mask >> i & 1}
        if all(u in C or v in C for (u, v) in edges):
            if mincov is None or len(C) < len(mincov):
                mincov = C
    assert len(mincov) == 2 and sum(deg[c] for c in mincov) == 10
    H = nx.Graph(); H.add_nodes_from(V)
    for u, v in edges:
        if u != v: H.add_edge(u, v)
    tb = tutte_berge(H); ge = gallai_edmonds(H)
    assert tb['formula_ok'] and tb['nu'] == 2 and tb['deficiency'] == 1
    assert len(ge['D']) == 3 and len(ge['A']) == 2
    assert residue_injection(Xwild, 2, len(Xwild)) is None
    print('WILD_EXAMPLE X=[deg<=3 in x1,x2]: |X|=10 n=2 D=7 |V|=5 |E|=9 loops=2 '
          'vm=4 vm_f=4 margin=', (n + 1) * vm - 2 * D)
    print('  min vertex cover size=2 sumdeg(cover)=10; |D|=7; cover_degree_bound=10 >= 7')
    print('  Tutte-Berge underlying H: nu=', tb['nu'], 'deficiency=', tb['deficiency'],
          'barrier=', tb['U'], 'GE |D|,|A|,|C|=', len(ge['D']), len(ge['A']), len(ge['C']))
    print('  residue-injection mod |X|=10: none; LP primal objective=', opt,
          'dual objective=', sum(dual.values()))

    # Check residue injection fails for all distinct wild vm<=5 types in the boxes
    types = {}
    for n_, Dmax in BOXES:
        for X in all_divsets(n_, Dmax):
            gd = graph_from_divset(X, n_)
            if gd['n1'] == 0 or gd['D'] == 0 or gd['nV1'] != gd['n1']:
                continue
            vm = vm_integral_from_graph(gd['V'], gd['edges'], gd['loops'])
            if (gd['n1'] + 1) * vm - 2 * gd['D'] < 0 and vm <= 5:
                key = (n_, gd['n1'], gd['D'], vm, len(X))
                types[key] = set(X)
    for key, Xset in types.items():
        n_, n1, Dv, vm_, ms = key
        assert residue_injection(Xset, n_, ms) is None
    print('WILD_VM_LE5_RESIDUE_TYPES', len(types), 'all fail residue injection:',
          list(types.keys()))

    # fractional rescue examples (wild but fractional tame) in box n=2,D<=6
    print('FRACTIONAL_RESCUED_EXAMPLES', len(rescued))
    for r in rescued:
        print('  margin,n,D,vm,vmf,|V|,|E|,loops,|X| =', r)
    w = rescued[0]
    # verify the first rescued example explicitly has vm_f = vm+1 and frac tame
    for X in all_divsets(2, 6):
        gd = graph_from_divset(X, 2)
        if gd['n1'] == 0 or gd['D'] == 0 or gd['nV1'] != gd['n1']:
            continue
        vm = vm_integral_from_graph(gd['V'], gd['edges'], gd['loops'])
        if (3 * vm - 2 * gd['D']) < 0:
            vmf = vm_fractional_vertex_cover(gd['V'], gd['edges'], gd['loops'])
            if 3 * vmf - 2 * gd['D'] >= 0:
                assert vmf == vm + 1
                print('  CERTIFIED fractional rescue: |X|=', len(X), 'n=2 D=', gd['D'],
                      'vm=', vm, 'vm_f=', vmf, '3*vm-2D=', 3 * vm - 2 * gd['D'],
                      '3*vm_f-2D=', 3 * vmf - 2 * gd['D'])
                break
    print('DIVSET CHECKS PASSED')

if __name__ == '__main__':
    main()
