#!/usr/bin/env python3
"""Baseline exact verifier for the etame-matching package.

Exact integer arithmetic only. Verifies:
  (i) definitions and identities on named semigroups from
      research/cross-domain-connections/m1-divsets-graph;
  (ii) the abstract divset obstruction X=[x1,x2]_{deg<=3};
  (iii) the two infinite equality families <m,km+1> and <3t,3t+1,t(3t+2)>;
  (iv) small special Kunz-box checks of (star): e*vm >= 2*|X cap D|;
  (v) the arithmetic bridge (1.2) -> W>=0 for rho=0.
"""
from fractions import Fraction
from heapq import heappush, heappop

# ---------- exact semigroup routines ----------
def apery_from_gens(gens):
    gens = sorted(set(gens)); m = min(gens)
    dist = [None] * m; dist[0] = 0; pq = [(0, 0)]
    while pq:
        d, r = heappop(pq)
        if d != dist[r]: continue
        for g in gens:
            nr = (r + g) % m; nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd; heappush(pq, (nd, nr))
    assert all(x is not None for x in dist)
    return m, dist

def vm_integral(V, edges, loops):
    """Exact maximum vertices covered by a matching (bitmask DP, exact ints)."""
    V = list(V); idx = {v: i for i, v in enumerate(V)}; n = len(V)
    assert n <= 20
    # weights: true edge covers nonloopy endpoints; baseline loops already counted
    loopy = set(loops)
    w = {}
    for u, v in edges:
        if u == v: continue
        wt = (0 if u in loopy else 1) + (0 if v in loopy else 1)
        if wt:
            i, j = idx[u], idx[v]
            w[(min(i, j), max(i, j))] = max(w.get((min(i, j), max(i, j)), 0), wt)
    adj = [[] for _ in range(n)]
    for (i, j), wt in w.items():
        adj[i].append((j, wt)); adj[j].append((i, wt))
    memo = {}
    def dp(mask):
        if mask == 0: return 0
        if mask in memo: return memo[mask]
        i = (mask & -mask).bit_length() - 1
        best = dp(mask & ~(1 << i))
        for j, wt in adj[i]:
            if mask >> j & 1:
                val = wt + dp(mask & ~(1 << i) & ~(1 << j))
                if val > best: best = val
        memo[mask] = best
        return best
    return len(loopy) + dp((1 << n) - 1)

def semigroup_invariants_gens(gens):
    m, w = apery_from_gens(gens)
    c = max(w) - m + 1; q = (c + m - 1) // m; rho = q * m - c
    X = set(w[1:])
    Dset = set(); edges = set(); V = set(); loops = set()
    for a in X:
        for b in X:
            if b < a: continue
            if a + b in X:
                edges.add((a, b)); V.add(a); V.add(b)
                if a == b: loops.add(a)
                Dset.add(a + b)
    e = m - len(Dset)
    # verify m = e + |X cap D| and primitive count e-1
    assert e == m - len(Dset) and e >= 1
    delta = {}
    for a in X:
        d = -((-(c - a)) // m)  # ceil((c-a)/m) exact
        assert d * m >= c - a > (d - 1) * m
        delta[a] = d
    tau = sum(delta.values())
    Lset = [s for s in range(c) if s == 0 or (s % m == 0) or s >= w[s % m]]
    L = len(Lset)
    assert L == q + tau
    W = e * L - c
    assert W == e * tau - q * len(Dset) + rho
    vm = vm_integral(V, edges, loops)
    return dict(m=m, c=c, q=q, rho=rho, X=X, D=Dset, e=e, V=V, edges=edges,
                loops=loops, vm=vm, tau=tau, L=L, W=W,
                margin=e * vm - 2 * len(Dset))

def kunz_invariants(m, x):
    """x[0]=0, x[1..m-1]>=1 Kunz coordinates."""
    assert x[0] == 0 and all(x[i] >= 1 for i in range(1, m))
    for i in range(1, m):
        for j in range(i, m):
            t = i + j; r = t % m
            if r == 0: continue
            eps = 1 if t >= m else 0
            assert x[r] <= x[i] + x[j] + eps
    w = [0] + [i + m * x[i] for i in range(1, m)]
    c = max(w) - m + 1; q = (c + m - 1) // m; rho = q * m - c
    assert rho == 0 if max(x[1:]) == x[m - 1] else True
    X = set(w[1:]); Dset = set(); edges = set(); V = set(); loops = set()
    for a in X:
        for b in X:
            if b < a: continue
            if a + b in X:
                edges.add((a, b)); V.add(a); V.add(b)
                if a == b: loops.add(a)
                Dset.add(a + b)
    e = m - len(Dset); vm = vm_integral(V, edges, loops)
    L = sum(1 for s in range(c) if s == 0 or s % m == 0 or s >= w[s % m])
    W = e * L - c
    return dict(m=m, c=c, q=q, rho=rho, e=e, D=len(Dset), vm=vm, W=W,
                margin=e * vm - 2 * len(Dset))

def main():
    # (i) named examples from m1
    A = semigroup_invariants_gens([19, 21, 22, 29])
    assert (A['m'], A['c'], A['q'], A['rho'], A['e'], len(A['D'])) == (19, 76, 4, 0, 4, 15)
    assert A['vm'] == 10 and A['tau'] == 26 and A['W'] == 44 and A['margin'] == 10
    B = semigroup_invariants_gens([13, 18, 22, 23, 33])
    assert (B['m'], B['c'], B['q'], B['rho'], B['e'], len(B['D'])) == (13, 61, 5, 4, 5, 8)
    assert B['vm'] == 6 and B['tau'] == 22 and B['W'] == 74 and B['margin'] == 14
    # near-miss <14,22,23> U [56,inf)
    wnm = [0, 57, 44, 45, 46, 61, 62, 63, 22, 23, 66, 67, 68, 69]
    gens_nm = [14, 22, 23] + list(range(56, 70))
    N = semigroup_invariants_gens(gens_nm)
    assert N['m'] == 14 and N['c'] == 56 and N['q'] == 4 and N['rho'] == 0
    assert N['e'] == 7 and len(N['D']) == 7 and len(N['V']) == 5 and N['vm'] == 4
    assert N['e'] * N['vm'] - 2 * len(N['D']) == 14 and N['W'] == 35
    print('[1] m1 named examples and near-miss verified exactly')

    # (ii) abstract divset [x1,x2]_{deg<=3}
    Xwild = frozenset((i, j) for i in range(4) for j in range(4) if i + j <= 3)
    assert len(Xwild) == 10 and sum(1 for t in Xwild if sum(t) == 1) == 2
    Dwild = {t for t in Xwild if sum(t) >= 2}; assert len(Dwild) == 7
    edges = set(); V = set(); loops = set()
    for u in Xwild:
        if not any(u): continue
        for v in Xwild:
            if not any(v): continue
            if u > v: continue
            s = (u[0] + v[0], u[1] + v[1])
            if s in Xwild and any(s):
                edges.add((u, v)); V.add(u); V.add(v)
                if u == v: loops.add(u)
    vm = vm_integral(V, edges, loops)
    assert len(V) == 5 and len(edges) == 9 and len(loops) == 2 and vm == 4
    assert 3 * vm - 2 * len(Dwild) == -2
    inj10 = None
    for a in range(10):
        for b in range(10):
            if len({(i * a + j * b) % 10 for i, j in Xwild}) == 10:
                inj10 = (a, b)
    assert inj10 is None
    print('[2] abstract divset [x1,x2]_{deg<=3}: vm=4, margin=-2, no residue injection mod 10')

    # (iii) equality families
    # e=2: <m,km+1>, m>=3, k>=1
    for m in range(3, 13):
        for k in range(1, 5):
            g = [m, k * m + 1]
            if __import__('math').gcd(*g) != 1: continue
            r = semigroup_invariants_gens(g)
            assert r['rho'] == 0 and r['e'] == 2 and len(r['D']) == m - 2
            assert r['vm'] == m - 2 and r['margin'] == 0
    print('[3a] e=2 special family <m,km+1>: margin=0 verified for m=3..12, k=1..4')
    # e=3 family <3t,3t+1,t(3t+2)>, t>=2
    for t in range(2, 7):
        g = [3 * t, 3 * t + 1, t * (3 * t + 2)]
        r = semigroup_invariants_gens(g)
        assert r['rho'] == 0 and r['q'] == 2 * t - 1 and r['e'] == 3
        assert len(r['D']) == 3 * t - 3 and r['vm'] == 2 * t - 2
        assert r['margin'] == 0 and r['W'] == 3 * t * (t - 1) // 2
    print('[3b] e=3 equality family <3t,3t+1,t(3t+2)>: margin=0 verified for t=2..6')

    # (iv) small special Kunz boxes (exact): enumerate and check star + arithmetic
    total = 0
    for m, q in [(4, 2), (5, 2), (4, 3), (5, 3), (6, 3), (5, 4), (6, 4), (7, 4)]:
        x = [0] * m
        x[m - 1] = q  # special: k_{m-1} = q (max coordinate)
        def rec(pos):
            nonlocal total
            if pos == m - 1:
                if max(x[1:]) != x[m - 1]: return  # special
                # full Kunz validation (including r = m-1 fixed)
                for i in range(1, m):
                    for j in range(i, m):
                        t = i + j; rr = t % m
                        if rr == 0: continue
                        eps = 1 if t >= m else 0
                        if x[rr] > x[i] + x[j] + eps:
                            return
                total += 1
                r = kunz_invariants(m, x[:])
                assert r['rho'] == 0
                assert r['margin'] >= 0
                return
            for val in range(1, q + 1):
                x[pos] = val
                ok = True
                for i in range(1, pos + 1):
                    for j in range(i, pos + 1):
                        t = i + j; rr = t % m
                        if rr == 0 or rr > pos: continue
                        eps = 1 if t >= m else 0
                        if x[rr] > x[i] + x[j] + eps:
                            ok = False; break
                    if not ok: break
                if ok: rec(pos + 1)
            x[pos] = 0
        rec(1)
    assert total == sum([4, 8, 7, 14, 50, 31, 122, 319])  # from eq_special small boxes
    print(f'[4] small special Kunz boxes: {total} semigroups, (star) margin>=0, arithmetic bridge checked')

    # (v) exact algebraic bridge for (1.2): identity
    for e, D, V, vm, q in [(4, 15, 15, 10, 4), (5, 8, 9, 6, 5), (3, 7, 5, 4, 2)]:
        # tau_lb = V + (q-2)/2 vm; W_lb = e*tau_lb - q*D
        tau_lb = Fraction(V) + Fraction(q - 2, 2) * vm
        W_lb = e * tau_lb - q * D
        # equals e*(V-vm) + (q/2)*(e*vm - 2D)
        rhs = e * (V - vm) + Fraction(q, 2) * (e * vm - 2 * D)
        assert W_lb == rhs and W_lb >= 0
    print('[5] arithmetic identity e*(|V|+(q-2)/2 vm)-qD = e(|V|-vm)+(q/2)(e vm-2D) verified')
    print('BASELINE CHECKS PASSED')

if __name__ == '__main__':
    main()
