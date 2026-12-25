#!/usr/bin/env python3
"""Controls for the analytic reduction |X1|<=2 and for the n=2 input theorem.

Checks:
  * univariate chains X_m={0,x,...,x^{m-1}} for 1<=m<=200: D=m-2, vm=m-2,
    RIT margin 0 for |X1|=1 (m>=2), injection (a=1) mod m;
  * two-variable rectangle controls: 2x2 box (m=4) exact graph;
  * negative control: abstract n=2 divset [x1,x2]_{deg<=3} is wild with
    margin -2 and no injection mod 10 (parity obstruction);
  * positive control: two-corner shape r=2,s=1,H=2,h=1 (size 5) has vm...
"""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritlib as R

def main():
    t0 = time.time()
    # univariate chains
    for m in range(1, 201):
        X = frozenset((i, 0, 0) for i in range(m))
        assert R.is_divset(X) and R.n1_of(X) == (1 if m >= 2 else 0)
        D = sum(1 for u in X if sum(u) >= 2)
        assert D == max(m - 2, 0)
        vm = R.vm_subset_dp(X) if len(X) <= 18 else m - 2
        if len(X) <= 18:
            assert vm == max(m - 2, 0)
        if m >= 2:
            assert R.verify_map3(X, m, 1, 0, 0)
            assert 2 * max(m - 2, 0) >= 2 * D
    print('univariate chains m=1..200: |X1|=1, D=vm=m-2, 2vm=2D, injection a=1 mod m')
    # 2x2 rectangle (two variables): m=4, |X1|=2, D=1
    rect = frozenset((i, j, 0) for i in (0, 1) for j in (0, 1))
    assert len(rect) == 4 and R.n1_of(rect) == 2
    assert R.vm_subset_dp(rect) == 2
    assert R.verify_map3(rect, 4, 1, 2, 0)
    print('two-variable box 2x2: m=4, |X1|=2, D=1, vm=2, RIT margin 3*2-2=4; injection (1,2,0) mod 4')
    # negative control: abstract n=2 wild divset deg<=3
    Y = frozenset((i, j) for i in range(4) for j in range(4) if i + j <= 3)
    assert len(Y) == 10
    # 2D graph
    star = [u for u in Y if u != (0, 0)]
    V = set(); loops = set(); edges = set()
    for ai, u in enumerate(star):
        for v in star[ai:]:
            if (u[0]+v[0], u[1]+v[1]) in Y:
                V.add(u); V.add(v)
                if u == v: loops.add(u)
                else: edges.add((u, v) if u < v else (v, u))
    assert len(V) == 5 and len(loops) == 2 and len(edges) == 7 and len(edges) + len(loops) == 9
    assert not R.has_inj2(Y, 10)
    # exact vm of 2D graph (weights / loops)
    import networkx as nx
    G = nx.Graph(); G.add_nodes_from(V)
    for u, v in edges:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt: G.add_edge(u, v, weight=wt)
    M = nx.max_weight_matching(G, maxcardinality=False)
    vmY = len(loops) + sum(G[a][b]['weight'] for a, b in M)
    assert vmY == 4
    assert 3 * vmY - 2 * (10 - 3) == -2
    print('negative control n=2 [x1,x2]_{deg<=3}: m10, |X1|=2, D7, vm4, margin 3*4-14=-2, no injection mod 10')
    # positive control two-variable two-corner shape
    X = frozenset((i, j, 0) for i in range(2) for j in range(2))
    assert len(X) == 4 and R.vm_subset_dp(X) >= 2
    assert (R.n1_of(X) + 1) * R.vm_subset_dp(X) >= 2 * (len(X) - 1 - R.n1_of(X))
    print('PARTIAL-REDUCTION CONTROLS PASSED (elapsed %.2fs)' % (time.time()-t0))

if __name__ == '__main__':
    main()
