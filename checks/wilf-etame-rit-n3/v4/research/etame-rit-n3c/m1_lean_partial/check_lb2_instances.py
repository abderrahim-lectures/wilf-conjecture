#!/usr/bin/env python3
"""Exact finite cross-check of the Lean theorem LB2_bound.

Enumerates all nonempty 3-variable downsets of size <= MAXM (MacMahon-complete
generator from research/etame-rit-n3/ritlib.py), keeps those with |X_1| = 3 and
at least two corners, and for every ordered pair of distinct corners w_i, w_j
verifies the integer inequality

    |B_{w_i}| - 2 + |L \\ B_{w_i}| + |E(i,j)| <= vm(G(X))

where B_w = {u in N^3 : u <= w}, L = looped vertices of G(X),
E(i,j) = #{u in U cap B_{w_j} : u notin B_{w_i}, w_j - u notin B_{w_i}},
and vm is computed by exact subset DP in ritlib.  All arithmetic is integer.
The printed totals are asserted; no floating point.
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "../../../research/etame-rit-n3"))
import ritlib as R

MAXM = 9

def leq(u, w):
    return u[0] <= w[0] and u[1] <= w[1] and u[2] <= w[2]

def boxset(w):
    return {(i, j, k) for i in range(w[0] + 1) for j in range(w[1] + 1) for k in range(w[2] + 1)}

def main():
    shapes = 0
    pairs = 0
    min_slack = None
    total_ok = 0
    for seq in R.gen_3d_downsets_max_size(MAXM):
        X = R.shape_from_seq(seq)
        if R.n1_of(X) != 3:
            continue
        C = R.corners_of(X)
        if len(C) < 2:
            continue
        shapes += 1
        vm = R.vm_subset_dp(X)
        V, loops, edges = R.graph_data(X)
        L = set(loops)
        for wi in C:
            Bi = boxset(wi)
            for wj in C:
                if wi == wj:
                    continue
                pairs += 1
                Bj = boxset(wj)
                E = 0
                for u in Bj:
                    if u in Bi:
                        continue
                    v = (wj[0] - u[0], wj[1] - u[1], wj[2] - u[2])
                    if v in Bi:
                        continue
                    if (2 * u[0], 2 * u[1], 2 * u[2]) not in X:
                        E += 1
                lhs = len(Bi) - 2 + len(L - Bi) + E
                assert lhs <= vm, (sorted(X), wi, wj, lhs, vm)
                slack = vm - lhs
                if min_slack is None or slack < min_slack:
                    min_slack = slack
                total_ok += 1
    print(f"LB2 finite cross-check: maxm={MAXM} shapes={shapes} pairs={pairs} ok={total_ok} min_slack={min_slack}")
    assert shapes == 360, shapes
    assert pairs == 2418, pairs
    assert min_slack == 0, min_slack
    print("LB2 INSTANCE CHECKS PASSED")

if __name__ == "__main__":
    main()
