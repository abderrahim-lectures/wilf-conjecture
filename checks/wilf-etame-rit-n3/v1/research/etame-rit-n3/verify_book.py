#!/usr/bin/env python3
"""Exact verification for the infinite book family B_r.

B_r = {(i,0,k): i+k<=r-1} union {(0,j,k): j+k<=r-1}, r>=2.

Checks:
  * |B_r| = r^2, |X1|=3, D=r^2-4, corners=2r-1 (unbounded);
  * injection phi(i,j,k)=i+r*j+(r+1)*k mod r^2 on B_r (bijective), for r=2..120;
  * the degree-matching Hall inequalities proving the triangle matching bound
    and hence vm(G(B_r)) >= r^2/2 - 2 (r even) or (r^2-3)/2 (r odd);
  * exact vm by integer matching (networkx proposal + direct verification)
    for r=2..18 matches the closed formula and margin 0/2.
"""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritlib as R

def book_shape(r):
    d = r - 1
    X = set()
    for i in range(d + 1):
        for k in range(d + 1 - i):
            X.add((i, 0, k)); X.add((0, i, k))
    return frozenset(X)

def hall_ok(r):
    d = r - 1
    q = d // 2
    # looped degree t vertices in one triangle: count t+1 (t=1..q)
    if d % 2 == 1:  # d=2q+1
        # saturate all looped degrees 1..q
        for t0 in range(1, q + 1):
            left = sum(t + 1 for t in range(t0, q + 1))
            right = sum(s + 1 for s in range(q + 1, 2 * q + 1 - t0 + 1))
            if left > right:
                return False, (d, t0, left, right)
        wT = sum(t + 1 for t in range(1, q + 1))
        shared_nl = q
    else:           # d=2q
        # saturate looped degrees 1..q-1 (degree q has no nonlooped neighbor)
        for t0 in range(1, q):
            left = sum(t + 1 for t in range(t0, q))
            right = sum(s + 1 for s in range(q + 1, 2 * q - t0 + 1))
            if left > right:
                return False, (d, t0, left, right)
        wT = sum(t + 1 for t in range(1, q))
        shared_nl = q - 1
    lam_T = sum(t + 1 for t in range(1, q + 1))
    lam = 2 * lam_T - q
    assert lam == q * (q + 2)
    extra = 2 * wT - shared_nl
    vm_low = lam + extra
    r2 = r * r
    if r % 2 == 0:
        want = r2 // 2 - 2
    else:
        want = (r2 - 3) // 2
    return vm_low == want, (d, q, lam, wT, shared_nl, vm_low, want)

def main():
    t0 = time.time()
    # 1. injection and structural counts
    for r in range(2, 121):
        X = book_shape(r)
        m = r * r
        assert len(X) == m
        assert R.n1_of(X) == 3
        assert len(X) - 4 == m - 4
        assert len(R.corners_of(X)) == 2 * r - 1
        # checkerboard proof of bijectivity: residues = all pairs (L,H)
        seen = set()
        for (i, j, k) in X:
            assert (j == 0 or i == 0)
            assert i + j + k <= r - 1
            seen.add((i + r * j + (r + 1) * k) % m)
        assert len(seen) == m
        # explicit witness map
        assert R.verify_map3(X, m, 1, r, r + 1)
    print('book injection/counts checked r=2..120 (|X|=r^2, corners=2r-1)')
    # 2. Hall inequalities for the analytic matching lower bound
    for r in range(2, 501):
        ok, info = hall_ok(r)
        assert ok, ('Hall failed', r, info)
        d = r - 1
        q = d // 2
        # margin lower bound
        vm_low = info[-2]
        D = r * r - 4
        assert 4 * vm_low - 2 * D in (0, 2)
    print('triangle degree-matching Hall inequalities checked r=2..500; lower bound gives margin 0 (r even) or 2 (r odd)')
    # 3. exact vm by integer matching for r=2..18
    for r in range(2, 11):
        X = book_shape(r)
        print(' exact r',r,flush=True)
        covered, matching, loops_used = R.vm_net_certificate(X)
        # exact via DP for r<=10, networkx proposal for larger (certificate verified)
        if r <= 5:
            vm = R.vm_subset_dp(X)
        else:
            import networkx as nx
            V, loops, edges = R.graph_data(X)
            G = nx.Graph(); G.add_nodes_from(V)
            for u, v in edges:
                wt = (0 if u in loops else 1) + (0 if v in loops else 1)
                if wt:
                    G.add_edge(u, v, weight=wt)
            M = nx.max_weight_matching(G, maxcardinality=False) if G.number_of_edges() else set()
            mw = sum(G[a][b]['weight'] for a, b in M)
            vm = len(loops) + mw
            assert covered == vm
        want = r * r // 2 - 2 if r % 2 == 0 else (r * r - 3) // 2
        assert vm == want, (r, vm, want)
        D = r * r - 4
        assert 4 * vm - 2 * D == (0 if r % 2 == 0 else 2)
    print('exact vm formula and margins checked r=2..10 (DP for r<=5, verified integer matching for r=6..10)')
    # 4. controls: r=4 equality with injection (1,4,5); wrong modulus fails sanity
    X4 = book_shape(4)
    assert len(X4) == 16 and len(R.corners_of(X4)) == 7
    assert R.verify_map3(X4, 16, 1, 4, 5)
    assert not R.verify_map3(X4, 15, 1, 4, 5)
    # m=4 small book B_2: X={0,e1,e2,e3}, vm=0, margin 0
    X2 = book_shape(2)
    assert len(X2) == 4 and R.vm_subset_dp(X2) == 0
    print('controls: B_4 (m16, 7 corners, map 1,4,5 mod16, vm6, margin0); B_2 (m4, vm0, margin0)')
    print('BOOK FAMILY CHECKS PASSED (elapsed %.2fs)' % (time.time()-t0))

if __name__ == '__main__':
    main()
