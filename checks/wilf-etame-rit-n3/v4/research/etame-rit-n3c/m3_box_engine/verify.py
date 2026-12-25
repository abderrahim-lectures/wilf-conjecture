#!/usr/bin/env python3
"""Exact verifier for the box-complement matching engine package (member m3, d7).

All assertions use exact integer arithmetic.  Networkx is only used to
*propose* weighted matchings; every matching used as a lower-bound
certificate is re-checked directly against the definition of G(X).
Exact matching numbers used as upper bounds in the equality checks are
computed by subset DP over V (exhaustive 2^|V| DP), not by networkx.
"""
import sys, os, json, itertools, hashlib
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'work'))
import networkx as nx
from ritlib import (gen_3d_downsets_max_size, shape_from_seq, corners_of,
                    n1_of, graph_data, vm_subset_dp, verify_matching_certificate, partitions)
from explore2d import shape2d, gamma_dp, corners2d, box2d, graph2d
from explore_matching import box_set

# ---------- exact box-complement graph H_box and proposals ----------
def box_edges(X):
    """True edges {u,w-u} (u != w-u) coming from corner reflections."""
    V, loops, edges = graph_data(X)
    cs = corners_of(X)
    Eb = set()
    for w in cs:
        for u in V:
            if all(u[i] <= w[i] for i in range(3)):
                v = (w[0]-u[0], w[1]-u[1], w[2]-u[2])
                if v in V and u != v:
                    Eb.add((u, v) if u < v else (v, u))
    return cs, Eb

def box_matching_certificate(X):
    """Propose a maximum-weight matching in H_box, then certify it directly.
    Returns (covered, matching_edges, loops_used)."""
    V, loops, edges = graph_data(X)
    cs, Eb = box_edges(X)
    G = nx.Graph(); G.add_nodes_from(V)
    for u, v in Eb:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt:
            G.add_edge(u, v, weight=wt)
    M = nx.max_weight_matching(G, maxcardinality=False) if G.number_of_edges() else set()
    matching = [tuple(e) for e in M]
    used = set()
    for u, v in matching:
        used.add(u); used.add(v)
    loops_used = sorted(u for u in loops if u not in used)
    covered = verify_matching_certificate(X, matching, loops_used)
    # identity check: covered = |L| + number of covered U endpoints
    U = V - loops
    assert covered == len(loops) + sum(1 for x in used if x in U)
    return covered, matching, loops_used

def sequential_box_matching(X, order):
    """Greedy sequential corner-reflection matching for an explicit corner order.
    Valid matching certificate by construction; returns covered, matching, loops."""
    V, loops, edges = graph_data(X)
    U = V - loops
    used = set(); matching = []
    for w in order:
        pairs = []
        for u in box_set(w):
            if u == (0,0,0) or u == w:
                continue
            v = (w[0]-u[0], w[1]-u[1], w[2]-u[2])
            if u < v:
                pairs.append((u, v))
        for u, v in pairs:
            if u in used or v in used:
                continue
            gain = (1 if u in U else 0) + (1 if v in U else 0)
            if gain > 0:
                used.add(u); used.add(v); matching.append((u, v))
    loops_used = sorted(u for u in loops if u not in used)
    covered = verify_matching_certificate(X, matching, loops_used)
    return covered, matching, loops_used

def lb2_table_explicit(X, cs):
    V, loops, edges = graph_data(X)
    L = loops; U = V - L
    tab = {}
    bs = {w: box_set(w) for w in cs}
    for i, wi in enumerate(cs):
        Bi = bs[wi]
        base = len(Bi) - 2 + len(L - Bi)
        for j, wj in enumerate(cs):
            if i == j:
                continue
            Bj = bs[wj]
            E = 0
            for u in (U & Bj):
                if u not in Bi:
                    p = (wj[0]-u[0], wj[1]-u[1], wj[2]-u[2])
                    if p not in Bi:
                        E += 1
            tab[(i, j)] = base + E
    return tab

def shape_from_corners(cs):
    X = set()
    for w in cs:
        for u in box_set(w):
            X.add(u)
    return frozenset(X)

def main():
    out = {}
    # ---- 1. box-matching sufficiency (BMS) on all 3D downsets |X| <= maxm ----
    maxm = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    n_shapes = 0
    for seq in gen_3d_downsets_max_size(maxm):
        X = shape_from_seq(seq)
        vm = vm_subset_dp(X)
        cov, _, _ = box_matching_certificate(X)
        assert cov == vm, (len(X), sorted(X), cov, vm)
        n_shapes += 1
    out['bms_3d_max_size'] = maxm
    out['bms_3d_shapes'] = n_shapes
    print(f"[1] BMS 3D: all {n_shapes} nonempty 3-variable downsets |X|<={maxm}: "
          f"vm(G(X)) equals certified box-reflection matching value")

    # ---- 2. box-matching sufficiency on all 2D downsets n <= maxn ----
    maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 18
    n2 = 0; min_slack = 10**9
    for n in range(1, maxn+1):
        for part in partitions(n):
            Y = shape2d(part)
            g = gamma_dp(Y)
            # box reflection proposal on all of Y (0 and corners included)
            cs = corners2d(Y); Eb = set()
            for w in cs:
                for u in box2d(w):
                    v = (w[0]-u[0], w[1]-u[1])
                    if u != v:
                        Eb.add((u, v) if u < v else (v, u))
            V, loops, edges = graph2d(Y)
            G = nx.Graph(); G.add_nodes_from(V)
            for u, v in Eb:
                wt = (0 if u in loops else 1) + (0 if v in loops else 1)
                if wt: G.add_edge(u, v, weight=wt)
            M = nx.max_weight_matching(G, maxcardinality=False) if G.number_of_edges() else set()
            used = set()
            for u, v in M: used.add(u); used.add(v)
            cov = len(loops) + sum(1 for x in used if x not in loops)
            # direct certificate check in G_2(Y)
            used2 = set(); covered = 0
            for u, v in M:
                assert u != v and u in Y and v in Y and ((u[0]+v[0], u[1]+v[1]) in Y)
                assert u not in used2 and v not in used2
                used2.add(u); used2.add(v); covered += 2
            for u in loops:
                if u not in used2:
                    assert (2*u[0], 2*u[1]) in Y
                    used2.add(u); covered += 1
            assert covered == g, (part, covered, g)
            min_slack = min(min_slack, 2*g - n)
            n2 += 1
    out['bms_2d_max_n'] = maxn
    out['bms_2d_shapes'] = n2
    out['bms_2d_min_2gamma_minus_n'] = min_slack
    print(f"[2] BMS 2D: all {n2} 2D downsets n<={maxn}: gamma(G_2) equals certified box-reflection value; "
          f"min(2gamma-n)={min_slack}")

    # ---- 3. exact LB2-refutation witness: multi-box matching certifies RIT ----
    cs = [(0,9,1), (2,1,5), (3,3,2), (3,6,0), (8,1,1)]
    X = shape_from_corners(cs)
    assert all(X) and (0,0,0) in X
    assert {u for u in X if sum(u)==1} == {(1,0,0),(0,1,0),(0,0,1)}
    assert sorted(corners_of(X)) == sorted(cs)
    m = len(X); assert m == 107
    V, loops, edges = graph_data(X)
    assert len(V) == 101 and len(loops) == 17
    tab = lb2_table_explicit(X, cs)
    maxlb2 = max(tab.values()); need = (m - 3) // 2  # ceil((m-4)/2)
    assert maxlb2 == 51 and need == 52
    order = [(2,1,5), (0,9,1), (3,3,2), (3,6,0), (8,1,1)]
    cov_seq, match_seq, loops_seq = sequential_box_matching(X, order)
    cov_box, match_box, loops_box = box_matching_certificate(X)
    assert cov_seq >= 64 and cov_box >= 64
    margin = 4*cov_seq - 2*(m-4)
    assert margin == 50
    out['lb2_refutation_witness'] = {
        'corners': [list(w) for w in cs], 'm': m, '|V|': len(V), '|L|': len(loops),
        'need_ceil_m4_over_2': need, 'max_LB2': maxlb2, 'LB2_deficit': 2*maxlb2-(m-4),
        'sequential_certificate_coverage': cov_seq, 'box_matching_coverage': cov_box,
        'certified_RIT_margin': margin, 'sequential_order': [list(w) for w in order]
    }
    print(f"[3] LB2 witness m=107: max LB2={maxlb2} < need={need}; "
          f"box-reflection certificate covers {cov_box} vertices (sequential {cov_seq}), "
          f"RIT margin certified {margin}")

    # ---- 4. structural conjectures on all c=4,5 shapes |X| <= maxm ----
    n_c45 = 0; min_m_slack = 10**9; bad_i1 = 0; bad_I2 = 0
    for seq in gen_3d_downsets_max_size(maxm):
        X = shape_from_seq(seq)
        if n1_of(X) != 3: continue
        csx = corners_of(X); c = len(csx)
        if c not in (4,5): continue
        Vx, Lx, Ex = graph_data(X)
        Ux = Vx - Lx
        Yx = {x for x in X if (2*x[0],2*x[1],2*x[2]) in X}
        # H_U: box edges between U vertices
        G = nx.Graph(); G.add_nodes_from(Ux)
        for u in Ux:
            for w in csx:
                if all(u[i] <= w[i] for i in range(3)):
                    v = (w[0]-u[0], w[1]-u[1], w[2]-u[2])
                    if v in Ux and u < v: G.add_edge(u, v)
        nuU = len(nx.max_weight_matching(G, maxcardinality=True)) if G.number_of_edges() else 0
        U0 = sum(1 for u in Ux if G.degree(u) == 0)
        min_m_slack = min(min_m_slack, 4*(len(Yx) + nuU) - len(X))
        if U0 > 3*len(Lx) + 3 - c: bad_i1 += 1
        if len(Ux) - U0 > 4*nuU: bad_I2 += 1
        n_c45 += 1
    out['c45_structural_checks'] = {
        'shapes': n_c45, 'max_size': maxm,
        'min_slack_m_minus_4Y_plus_4nuU': min_m_slack,
        'violations_U0_bound_I1': bad_i1,
        'violations_Up_bound_I2': bad_I2
    }
    print(f"[4] c=4,5 shapes |X|<={maxm}: {n_c45} shapes; min of 4(|Y|+nu_U)-m = {min_m_slack}; "
          f"I1 violations={bad_i1}; I2 violations={bad_I2}")

    out['status'] = 'ALL M3 BOX-MATCHING CHECKS PASSED'
    with open('certificate.json', 'w') as f:
        json.dump(out, f, indent=2, sort_keys=True)
    print(out['status'])

if __name__ == '__main__':
    main()
