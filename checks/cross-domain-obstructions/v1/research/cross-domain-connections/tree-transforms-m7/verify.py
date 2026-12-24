#!/usr/bin/env python3
"""Exact checks for the tree-transform / asymptotic report (direction 7).

All arithmetic is Python int.  No floating point is used in any assertion.
Run from anywhere: python3 verify.py
"""
import sys, collections

# ----------------------------------------------------------------------------
# Exact numerical-semigroup toolkit from first principles
# ----------------------------------------------------------------------------

def closure_below(gens, c):
    gens = sorted(set(g for g in gens if 0 < g < c))
    reach = [False] * c
    reach[0] = True
    for g in gens:
        for x in range(g, c):
            if reach[x - g]:
                reach[x] = True
    return frozenset(i for i in range(c) if reach[i])


def normalize_from_gens(gens, c):
    """Return (below_tuple, c) for S=<gens> U [c,inf), assuming c is a conductor."""
    below = closure_below([g for g in gens if g < c], c)
    assert 0 in below and (c - 1) not in below, (gens, c)
    # Check closure including >=c: enough that below + below below c is closed
    # and no x in below has x+g below c missing.
    bs = set(below)
    for x in bs:
        for g in gens:
            if g >= c:
                continue
            y = x + g
            if y < c:
                assert y in bs, ("not closed", gens, c, x, g)
    return tuple(sorted(below)), c


def invariants_from_below(below, c):
    """Exact invariants of S = (below subset [0,c)) U [c,inf)."""
    below = tuple(sorted(below))
    Sbelow = set(below)
    assert 0 in Sbelow and (c - 1) not in Sbelow, (below, c)
    if below == (0,):
        # ordinary semigroup {0} U [c, inf)
        m = c
        assert m >= 1
        X = [0] + [m + r for r in range(1, m)]
        P = tuple(range(m, 2 * m))
        if c == 1:  # N
            P = (1,)
        L = (0,)
        lL = 1
        q = 1 if c > 0 else 0
        rho = q * m - c if q else 0
        pvec = [0] * (q + 1)
        if q >= 1:
            pvec[1] = m
        return dict(below=below, c=c, m=m, q=q, rho=rho, g=c - 1,
                    L=L, lL=lL, P=P, e=len(P), n=0, p=pvec,
                    alpha=[1] + [0] * q, X=tuple(X), d_q=0,
                    W=len(P) - c if q == 1 else len(P), W0=0)
    m = min(x for x in below if x > 0)
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho <= m - 1

    def inS(x):
        return x >= c or x in Sbelow

    # Apéry set w.r.t. m
    X = [0] * m
    for r in range(1, m):
        x = r
        while x < c and x not in Sbelow:
            x += m
        assert x >= c or x in Sbelow
        X[r] = x
    assert max(X) - m + 1 == c, ("conductor mismatch", below, c, X)

    # minimal generators / primitives
    P = []
    for x in range(m, c + m):
        if not inS(x):
            continue
        if x == m:
            P.append(x)
            continue
        dec = False
        for a in range(m, x // 2 + 1):
            if inS(a) and inS(x - a):
                dec = True
                break
        if not dec:
            P.append(x)
    P = tuple(P)
    e = len(P)
    L = tuple(x for x in range(c) if inS(x))
    lL = len(L)
    n = sum(1 for p in P if p < c)

    def lev(x):
        return (x + rho) // m

    plev = [0] * (q + 1)
    for x in P:
        j = lev(x)
        assert 1 <= j <= q, ("primitive level", x, j, q)
        plev[j] += 1
    alpha = [0] * (q + 1)
    alpha[0] = 1
    Pset = set(P)
    for r in range(1, m):
        x = X[r]
        j = lev(x)
        if 1 <= j <= q - 1:
            alpha[j] += 1
        elif j == q:
            if x not in Pset:
                alpha[q] += 1
        else:
            raise AssertionError(("Apery level", x, j, q))
    d_q = sum(alpha)
    assert d_q == m - plev[q]
    assert lL == sum((q - i) * alpha[i] for i in range(q))
    W = e * lL - c
    W0 = n * lL - q * d_q + rho
    assert W == W0 + plev[q] * (lL - q)
    return dict(below=below, c=c, m=m, q=q, rho=rho, g=c - lL,
                L=L, lL=lL, P=P, e=e, n=n, p=plev, alpha=alpha,
                X=tuple(X), d_q=d_q, W=W, W0=W0)


def invariants_from_gens(gens, c):
    below, c = normalize_from_gens(gens, c)
    return invariants_from_below(below, c)


def tree_levels(gmax):
    """All numerical semigroups of genus <= gmax, by the ordinary semigroup tree."""
    levels = [[] for _ in range(gmax + 1)]
    # genus 1: <2,3> = {0} U [2,inf)
    levels[1].append(invariants_from_below((0,), 2))
    for g in range(1, gmax):
        for inv in levels[g]:
            c, m = inv['c'], inv['m']
            for x in inv['P']:
                if c <= x < c + m:
                    below2 = set(inv['below'])
                    below2.update(range(c, x))
                    inv2 = invariants_from_below(tuple(sorted(below2)), x + 1)
                    assert inv2['g'] == g + 1, (g, x, inv2['g'])
                    levels[g + 1].append(inv2)
    return levels


# ----------------------------------------------------------------------------
# Cisto A-tree and Bras-Amoros/Cisto B-tree
# ----------------------------------------------------------------------------

def key(inv):
    return (inv['m'], inv['below'])


def special_gaps(inv):
    """All h in H(S) with 2h in S and h+s in S for every s in S, s>0."""
    c = inv['c']
    F = c - 1
    L = set(inv['below'])
    out = []
    for h in range(1, F + 1):
        if h in L:
            continue
        if 2 * h < c and (2 * h) not in L:
            continue
        ok = True
        for s in L:
            if s == 0:
                continue
            t = h + s
            if t <= F and t not in L:
                ok = False
                break
        if ok:
            out.append(h)
    return out


def Amap(inv):
    """Cisto's A(S)=(S U {h})\\{m}, h=max(SG(S)\\{F}); None if S is special."""
    F = inv['c'] - 1
    sg = special_gaps(inv)
    nonF = [h for h in sg if h != F]
    if not nonF:
        return None
    h = max(nonF)
    m = inv['m']
    # Cisto's special case: no special gap > m
    if h <= m:
        return None
    below = set(inv['below'])
    below.add(h)
    below.discard(m)
    return invariants_from_below(tuple(sorted(below)), inv['c'])


def Bmap(inv):
    """B(S)=(S U {u(S)})\\{m}, u(S)=max(H(S)\\{F}); None for almost-ordinary/ordinary."""
    F = inv['c'] - 1
    L = set(inv['below'])
    gaps = [x for x in range(1, F) if x not in L]  # exclude F
    if not gaps:
        return None
    u = max(gaps)
    if u < inv['m']:
        return None
    below = set(L)
    below.add(u)
    below.discard(inv['m'])
    return invariants_from_below(tuple(sorted(below)), inv['c'])


# ----------------------------------------------------------------------------
# Helpers for group-wise tree analysis
# ----------------------------------------------------------------------------

def groups_by_gn(levels, gmin=4):
    by = collections.defaultdict(list)
    for g in range(gmin, len(levels)):
        for inv in levels[g]:
            by[(g, inv['lL'])].append(inv)
    return by


def tree_leaves(lst, mapfn):
    """Return (leaves_keys, map_by_key, children_by_key) in one (g,n) group."""
    maps = {}
    children = collections.defaultdict(list)
    for inv in lst:
        k = key(inv)
        a = mapfn(inv)
        maps[k] = a
        if a is not None:
            children[key(a)].append(inv)
    leaves = set()
    for inv in lst:
        k = key(inv)
        if maps[k] is None and mapfn is Amap:
            continue  # special root excluded from H_{g,n}
        if k not in children:
            leaves.add(k)
    return leaves, maps, children


# ----------------------------------------------------------------------------
# Main verification
# ----------------------------------------------------------------------------

def main():
    G = 20
    print("Building all numerical semigroups of genus <= %d ..." % G)
    levels = tree_levels(G)
    total = sum(len(levels[g]) for g in range(1, G + 1))
    print("  total non-N semigroups genus<=%d: %d" % (G, total))

    # 1. Transform laws, exact.
    print("Checking A/B transform laws on all genus<=%d semigroups ..." % G)
    nA = nB = 0
    for g in range(2, G + 1):
        for inv in levels[g]:
            # A on non-special semigroups (only those with h>m per Cisto)
            a = Amap(inv)
            if a is not None:
                nA += 1
                assert a['c'] == inv['c']
                assert a['g'] == inv['g']
                assert a['lL'] == inv['lL']
                assert a['W'] == inv['W'] + (a['e'] - inv['e']) * inv['lL']
            b = Bmap(inv)
            if b is not None:
                nB += 1
                assert b['c'] == inv['c']
                assert b['g'] == inv['g']
                assert b['lL'] == inv['lL']
                assert b['e'] >= inv['e'], ("B e monotone", inv['m'], inv['c'], b['e'], inv['e'])
                assert b['W'] >= inv['W']
    print("  checked %d A-transforms and %d B-transforms" % (nA, nB))

    # 2. Census and leaf-set comparison for 4<=g<=18, 2<=n<=g-2.
    print("\nLeaf census (restricted groups 2<=|L|<=g-2):")
    print(" g   total_restricted   #A_leaves   #B_leaves   #intersection   #union")
    by = groups_by_gn(levels)
    diff_Bonly_min = None
    diff_Aonly_min = None
    witnesses = {}
    for g in range(4, 19):
        FA, FB = set(), set()
        tot_res = 0
        for (gg, lL), lst in sorted(by.items()):
            if gg != g or not (2 <= lL <= g - 2):
                continue
            tot_res += len(lst)
            LA, mapsA, childA = tree_leaves(lst, Amap)
            LB, mapsB, childB = tree_leaves(lst, Bmap)
            for k in LA:
                FA.add((lL, k))
            for k in LB:
                FB.add((lL, k))
            # record first witnesses of both non-inclusions
            for k in sorted(LB - LA):
                if diff_Bonly_min is None or g < diff_Bonly_min[0]:
                    diff_Bonly_min = (g, lL, k)
                    # witness semigroup and one A-child if it is not A-leaf
                    inv = next(x for x in lst if key(x) == k)
                    ach = childA.get(k, [])
                    witnesses['B_only'] = (inv, ach)
            for k in sorted(LA - LB):
                if diff_Aonly_min is None or g < diff_Aonly_min[0]:
                    diff_Aonly_min = (g, lL, k)
                    inv = next(x for x in lst if key(x) == k)
                    bch = childB.get(k, [])
                    witnesses['A_only'] = (inv, bch)
        print(" %2d   %14d   %9d   %9d   %12d   %6d" %
              (g, tot_res, len(FA), len(FB), len(FA & FB), len(FA | FB)))

    print("\nCisto Remark 6.10 (leaf-set comparability), exact first omissions:")
    assert diff_Bonly_min[0] == 7 and diff_Bonly_min[1] == 5
    invB, ach = witnesses['B_only']
    assert invB['m'] == 6 and invB['c'] == 12 and invB['e'] == 4
    assert invB['P'] == (6, 7, 9, 10)
    print("  B-leaf not A-leaf, first at (g,|L|)=(7,5):")
    print("    m=%d c=%d L=%s P=%s e=%d W=%d" %
          (invB['m'], invB['c'], invB['below'], invB['P'], invB['e'], invB['W']))
    print("    has A-child: %s" %
          [(x['m'], x['c'], x['P'], x['e'], x['W']) for x in ach])
    assert len(ach) >= 1

    assert diff_Aonly_min[0] == 9 and diff_Aonly_min[1] == 6
    invA, bch = witnesses['A_only']
    assert invA['m'] == 6 and invA['c'] == 15 and invA['e'] == 5
    print("  A-leaf not B-leaf, first at (g,|L|)=(9,6):")
    print("    m=%d c=%d L=%s P=%s e=%d W=%d" %
          (invA['m'], invA['c'], invA['below'], invA['P'], invA['e'], invA['W']))
    print("    has B-child: %s" %
          [(x['m'], x['c'], x['P'], x['e'], x['W']) for x in bch])
    assert len(bch) >= 1

    # 3. Cisto Remark 5.11: a non-leaf with all A-children of larger e.
    print("\nChecking Cisto Remark 5.11 (existence of an e-non-increasing A-child):")
    remark_witness = None
    for (g, lL), lst in sorted(by.items()):
        if not (2 <= lL <= g - 2):
            continue
        LA, mapsA, childA = tree_leaves(lst, Amap)
        for k, ch in childA.items():
            # non-special node (has A-parent or children; root is special not in keys with map)
            if not ch:
                continue
            # find inv with key k
            inv = next((x for x in lst if key(x) == k), None)
            if inv is None:
                continue
            if Amap(inv) is None:
                continue
            if all(c['e'] > inv['e'] for c in ch):
                cand = (g, lL, inv, ch)
                if remark_witness is None or (g, lL) < remark_witness[:2]:
                    remark_witness = cand
    assert remark_witness is not None
    g0, l0, Tw, chT = remark_witness
    assert (g0, l0) == (20, 18)
    assert Tw['m'] == 12 and Tw['c'] == 38 and Tw['e'] == 7
    assert Tw['P'] == (12, 14, 16, 19, 20, 22, 29)
    assert len(chT) == 1 and chT[0]['e'] == 8
    assert special_gaps(Tw) == [10, 27, 37]
    # direct derivation of that unique child: h=10, U=T U {h} irreducible, y=19
    bU = set(Tw['below']); bU.add(10)
    U = invariants_from_below(tuple(sorted(bU)), Tw['c'])
    assert U['P'] == (10, 12, 14, 16, 19) and special_gaps(U) == [37]
    bS = set(bU); bS.discard(19)
    Sdirect = invariants_from_below(tuple(sorted(bS)), Tw['c'])
    assert Sdirect['P'] == chT[0]['P']
    assert key(Amap(Sdirect)) == key(Tw)
    print("  first counterexample at (g,|L|)=(%d,%d):" % (g0, l0))
    print("    T: m=%d c=%d |L|=%d e=%d W=%d P=%s" %
          (Tw['m'], Tw['c'], Tw['lL'], Tw['e'], Tw['W'], Tw['P']))
    print("    only A-child S: m=%d c=%d e=%d W=%d P=%s" %
          (chT[0]['m'], chT[0]['c'], chT[0]['e'], chT[0]['W'], chT[0]['P']))
    assert chT[0]['m'] == 10 and chT[0]['c'] == 38 and chT[0]['e'] == 8
    assert chT[0]['P'] == (10, 12, 14, 16, 29, 31, 33, 35)
    print("  hence A(S)=T and e(S)=8>7=e(T); Remark 5.11 has answer 'no'.")

    # 4. Infinite simultaneous-leaf family S_{m,k}=<m,m+1,...,m+k-1>.
    print("\nChecking the family S_{m,k}=<m,m+1,...,m+k-1> (3<=k, m>=2k-1):")
    checked_family = 0
    for k in range(3, 8):
        d = k - 1
        for m in list(range(2 * k - 1, 41)) + [50, 71, 100]:
            if m < 2 * k - 1:
                continue
            q = (m - 1 + d - 1) // d       # ceil((m-1)/d)
            c = q * m
            below, c2 = normalize_from_gens(list(range(m, m + k)), c)
            assert c2 == c
            inv = invariants_from_below(below, c2)
            assert inv['m'] == m
            assert inv['q'] == q and inv['rho'] == 0
            assert inv['lL'] == q + d * q * (q - 1) // 2
            assert inv['e'] == k and inv['n'] == k
            assert inv['p'][q] == 0
            assert inv['P'] == tuple(range(m, m + k))
            assert inv['W'] == inv['W0'] == k * inv['lL'] - c > 0
            F = c - 1
            u = max(x for x in range(1, F) if x not in set(inv['below']))
            assert u > m + k - 1
            assert not any(u < p < F for p in inv['P'])  # Type A B-leaf
            assert all(h >= m for h in special_gaps(inv))  # no SG below m -> A-leaf
            assert inv['W'] > 0
            checked_family += 1
    print("  checked %d concrete members exactly; all formulas and leaf criteria hold" % checked_family)

    # Also check an asymptotic spot at large m without enumerating c ~ m^2:
    for k in (3, 5, 10, 17):
        d = k - 1
        for m in (10**6 + 1, 10**6 + k + 7):
            q = (m - 1 + d - 1) // d
            assert q * m - 1 >= m + k - 1  # u gap > max primitive for these
            lL = q + d * q * (q - 1) // 2
            W = k * lL - q * m
            assert W > 0
            # positivity inequality from proof: W = q*(k + k*d*(q-1)/2 - m)
            assert W == q * (k + k * d * (q - 1) // 2 - m)
            assert m <= d * q + 1
    print("  large-m formula spot checks passed for k=3,5,10,17, m~1e6.")

    print("\nALL EXACT CHECKS PASSED")


if __name__ == '__main__':
    main()
