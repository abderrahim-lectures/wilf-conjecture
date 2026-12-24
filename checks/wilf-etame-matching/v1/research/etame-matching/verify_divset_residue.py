#!/usr/bin/env python3
"""Exact residue-injection tests on abstract monomial divsets.

Checks:
  * boxes (n,D)=(2,6),(3,3),(4,2): counts, 408 wild active divsets, and
    every wild active divset fails linear residue injection mod |X|;
  * every divset in (2,6),(3,3),(2,7) that does admit a linear residue
    injection mod |X| satisfies (|X1|+1)*vm(G(X)) >= 2*|D(X)|.
All arithmetic integer; matching numbers by exact subset DP.
"""
import sys, itertools
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] /
                       'cross-domain-connections' / 'm1-divsets-graph'))
from lib import all_divsets, graph_from_divset

def vm_dp(V, edges, loops):
    V = list(V); idx = {v: i for i, v in enumerate(V)}; n = len(V)
    loopy = set(loops)
    adj = [[] for _ in range(n)]
    seen = {}
    for u, v in edges:
        if u == v: continue
        wt = (0 if u in loopy else 1) + (0 if v in loopy else 1)
        if wt:
            i, j = idx[u], idx[v]
            if i > j: i, j = j, i
            if (i, j) not in seen or wt > seen[(i, j)]:
                seen[(i, j)] = wt
    for (i, j), wt in seen.items():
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

def has_injection(X, n, m):
    """Exact existence of linear phi: Z^n -> Z/m injective on X.

    Uses bitmasks over the last coordinate for n<=3.
    """
    Xl = list(X)
    if n == 1:
        for a in range(m):
            if len({(e[0] * a) % m for e in Xl}) == m: return True
        return False
    if n == 2:
        for a in range(m):
            for b in range(m):
                seen = set()
                ok = True
                for e in Xl:
                    r = (e[0] * a + e[1] * b) % m
                    if r in seen: ok = False; break
                    seen.add(r)
                if ok: return True
        return False
    if n == 3:
        # precompute masks[d][R] = bitmask of c with (R+d*c)%m == 0
        full = (1 << m) - 1
        masks = [[0] * m for _ in range(m)]
        for d in range(m):
            for R in range(m):
                mk = 0
                for c in range(m):
                    if (R + d * c) % m == 0: mk |= 1 << c
                masks[d][R] = mk
        # difference vectors; pairs with same monomial excluded
        diffs = []
        L = len(Xl)
        for u in range(L):
            for v in range(u + 1, L):
                diffs.append((Xl[u][0] - Xl[v][0],
                              Xl[u][1] - Xl[v][1],
                              Xl[u][2] - Xl[v][2]))
        for a in range(m):
            for b in range(m):
                bad = 0
                possible = True
                for d0, d1, d2 in diffs:
                    R = (d0 * a + d1 * b) % m
                    if d2 == 0:
                        if R == 0:
                            possible = False; break
                    else:
                        bad |= masks[d2][R]
                        if bad == full:
                            possible = False; break
                if possible:
                    return True
        return False
    raise AssertionError('n>3 not needed')

def main():
    # Wild injection failure on the three m1 divset boxes
    counts = dict(total=0, active=0, tame=0, wild=0, wild_fail_inj=0)
    wild_list = []
    wild_seen = 0
    for n, Dmax in [(2, 6), (3, 3), (4, 2)]:
        box_wild = 0
        for X in all_divsets(n, Dmax):
            counts['total'] += 1
            gd = graph_from_divset(X, n)
            if gd['n1'] == 0 or gd['D'] == 0 or gd['nV1'] != gd['n1']:
                continue
            counts['active'] += 1
            vm = vm_dp(gd['V'], gd['edges'], gd['loops'])
            marg = (gd['n1'] + 1) * vm - 2 * gd['D']
            if marg < 0:
                counts['wild'] += 1; box_wild += 1
                ms = len(X)
                if has_injection(X, n, ms):
                    raise AssertionError(('wild injective', n, Dmax, sorted(X), ms, vm, marg))
                counts['wild_fail_inj'] += 1
                wild_list.append((n, ms, gd['n1'], gd['D'], vm, marg, X))
            else:
                counts['tame'] += 1
        print(f'BOX n={n} D<={Dmax}: wild={box_wild} all fail residue injection mod |X|')
    assert counts['total'] == 5263 and counts['active'] == 4822
    assert counts['tame'] == 4414 and counts['wild'] == 408
    assert counts['wild_fail_inj'] == 408
    print('[1] all 408 wild active divsets fail residue injection mod |X|')

    # Generalized residue-injection inequality: for a divset X embedded mod m,
    # (|X1|+1+(m-|X|))*vm >= 2|D|.  Find the minimal injective modulus m0>=|X|.
    hist = {}
    for n, ms, n1, D, vm, marg, X in wild_list:
        m0 = None
        for m in range(ms, ms + 50):
            if has_injection(X, n, m):
                m0 = m; break
        assert m0 is not None
        eff = (n1 + 1 + (m0 - ms)) * vm - 2 * D
        assert eff >= 0, ('RIT_m violation', n, ms, n1, D, vm, m0, eff)
        hist[m0 - ms] = hist.get(m0 - ms, 0) + 1
    print('[1b] all 408 wild divsets satisfy generalized RIT_m at minimal modulus m0;',
          'delta=m0-|X| histogram', dict(sorted(hist.items())))

    # Injection => tame on (2,6),(3,3),(2,7) all divsets (including inactive)
    inj_counts = {}
    for n, Dmax in [(2, 6), (3, 3), (2, 7)]:
        inj = 0
        for X in all_divsets(n, Dmax):
            n1 = sum(1 for t in X if sum(t) == 1)
            D = sum(1 for t in X if sum(t) >= 2)
            if D == 0: continue
            ms = len(X)
            if has_injection(X, n, ms):
                inj += 1
                gd = graph_from_divset(X, n)
                vm = vm_dp(gd['V'], gd['edges'], gd['loops'])
                marg = (n1 + 1) * vm - 2 * D
                assert marg >= 0, ('injective non-tame', n, Dmax, ms, n1, D, vm, marg)
        inj_counts[(n, Dmax)] = inj
        print(f'BOX n={n} D<={Dmax}: {inj} injective divsets (D>0), all satisfy (|X1|+1)vm>=2D')
    assert inj_counts == {(2, 6): 214, (3, 3): 787, (2, 7): 361}
    print('[2] residue-injective divsets are tame in the tested boxes')
    print('DIVSET RESIDUE CHECKS PASSED')

if __name__ == '__main__':
    main()
