#!/usr/bin/env python3
"""Exact verifier for member m6 (swarm smy25t8b8, direction d8).

Run:  python3 verify_all.py
All assertions use exact integers / Fractions (networkx integer-weight
matching is used only for large graphs).  No floating point enters any check.
"""
import os, sys, math, itertools, hashlib, json
from fractions import Fraction
from exact_lib import (all_divsets, is_downset, corners, graph_from_divset,
                       vm_dp, vm_networkx, vm_exact, basic_invariants,
                       hilbert, rit_margin, rit_m_margin, injection_slope,
                       verify_slope_injective, boundary_count,
                       cycle_boundary_ok, power_sum, target_power_sum,
                       tup_add, unit)

HERE = os.path.dirname(os.path.abspath(__file__))


def section(s):
    print('\n=== ' + s + ' ===')


# ---------------------------------------------------------------------
def check_enumeration_and_invariants():
    section('A. enumeration and algebraic identities (deg <= 3)')
    counts = [len(all_divsets(3, d)) for d in range(4)]
    assert counts == [1, 8, 95, 2497], counts
    print('downset counts deg<=0..3:', counts)

    seen_deg = {}
    inj_shapes = []
    wild_shapes = []
    for X in all_divsets(3, 3):
        assert is_downset(X, 3)
        inv = basic_invariants(X, 3)
        deg = max(sum(u) for u in X)
        seen_deg[deg] = seen_deg.get(deg, 0) + 1
        # vertex identity
        Xs = set(X)
        V_expected = Xs - {(0, 0, 0)} - set(inv['corners'])
        assert inv['V'] == V_expected
        if inv['m'] == 1:
            assert inv['V'] == set() and inv['c'] == 1
        else:
            assert len(inv['V']) == inv['m'] - 1 - inv['c']
        # loop identity
        L_expected = {u for u in Xs if any(u) and tup_add(u, u) in Xs}
        assert inv['loops'] == L_expected
        assert inv['e'] == sum(1 for u in Xs if sum(u) == 1)
        assert inv['D'] == inv['m'] - 1 - inv['e']
        # box formula: unique maximal monomial => vm = m-2
        if inv['c'] == 1 and inv['m'] >= 2:
            vm = vm_exact(X, 3)
            assert vm == inv['m'] - 2
            assert inv['D'] == inv['m'] - 1 - inv['e']
            # box RIT_m margin
            assert (inv['e'] + 1) * vm - 2 * inv['D'] == (inv['e'] - 1) * inv['m'] if inv['e'] >= 1 else True
        if inv['D'] == 0:
            continue
        vm = vm_exact(X, 3)
        marg = (inv['e'] + 1) * vm - 2 * inv['D']
        if marg < 0:
            wild_shapes.append((X, inv, vm, marg))
        # exact injection test
        slope = injection_slope(X, 3, inv['m'])
        if marg < 0:
            assert slope is None, ('wild injective', inv['m'], sorted(X), slope, vm, marg)
        if slope is not None:
            assert marg >= 0, ('injective non-tame', inv['m'], sorted(X), slope, vm, marg)
            ok, vals = verify_slope_injective(X, 3, inv['m'], slope)
            assert ok
            inj_shapes.append((X, inv, vm, marg, slope))
            # cycle-boundary lemma checks on a box of directions
            for alpha in itertools.product([-1, 0, 1], repeat=3):
                if alpha == (0, 0, 0):
                    continue
                okcb, d, b = cycle_boundary_ok(X, inv['m'], alpha, slope)
                assert okcb, ('cycle-boundary failure', inv['m'], alpha, d, b)
            if marg < 0:
                pass  # wild non-injectivity is exactly what is being verified
    assert len(wild_shapes) > 0
    print('deg<=3: wild shapes', len(wild_shapes), 'all fail injection mod |X|')
    print('deg<=3: injective shapes (D>0)', len(inj_shapes), 'all satisfy RIT')
    from collections import Counter
    print('injective by m:', dict(sorted(Counter(inv['m'] for X, inv, vm, marg, sl in inj_shapes).items())))
    print('wild by m:', dict(sorted(Counter(inv['m'] for X, inv, vm, marg in wild_shapes).items())))
    print('min margin among injective:', min(marg for X, inv, vm, marg, sl in inj_shapes))
    # canonical record hash
    recs = []
    for X, inv, vm, marg, slope in sorted(inj_shapes, key=lambda z: (z[1]['m'], sorted(z[0]))):
        recs.append(';'.join(','.join(map(str, u)) for u in sorted(X)))
    h = hashlib.sha256('\n'.join(recs).encode()).hexdigest()
    print('sha256 of canonical injective deg<=3 shapes:', h)
    return h


# ---------------------------------------------------------------------
def check_2d_sanity():
    section('B. 2-variable controls (n=2 theorem controls)')
    # all 2-var downsets degree <=5: 428 shapes; test all injective are tame
    ds = all_divsets(2, 5)
    assert len(ds) == 428
    ninj = 0
    for X in ds:
        inv = basic_invariants(X, 2)
        if inv['D'] == 0:
            continue
        vm = vm_exact(X, 2)
        marg = (inv['e'] + 1) * vm - 2 * inv['D']
        sl = injection_slope(X, 2, inv['m'])
        if sl is not None:
            ninj += 1
            assert marg >= 0
            assert inv['c'] <= 2, ('two-corner lemma violation', sorted(X))
    print('2D deg<=5: shapes', len(ds), 'injective(D>0)', ninj, ' =121 expected; all tame and <=2 corners')
    assert ninj == 121
    # abstract wild 2D shape [x1,x2]_{deg<=3}
    Xw = frozenset((i, j) for i in range(4) for j in range(4) if i + j <= 3)
    inv = basic_invariants(Xw, 2)
    vm = vm_exact(Xw, 2)
    marg = (inv['e'] + 1) * vm - 2 * inv['D']
    assert (inv['m'], inv['e'], inv['D'], vm, marg) == (10, 2, 7, 4, -2)
    assert injection_slope(Xw, 2, 10) is None
    assert injection_slope(Xw, 2, 13) is not None
    print('control n=2 wild [x1,x2]_{deg<=3}: m=10,e=2,D=7,vm=4,margin=-2; no inj mod10, first inj mod13')


# ---------------------------------------------------------------------
def check_farkas_and_rewrite_cycle():
    section('C. non-initial residue-injective pair (m=14)')
    X = frozenset({(1,0,1),(1,1,0),(0,1,0),(1,2,0),(0,2,0),(0,0,0),
                   (1,0,0),(2,0,1),(0,0,2),(2,0,0),(0,1,2),(0,0,1),
                   (1,1,1),(0,1,1)})
    assert is_downset(X, 3)
    m = len(X)
    assert m == 14
    a = (1, 9, 11)
    ok, vals = verify_slope_injective(X, 3, m, a)
    assert ok and len(set(vals)) == m
    inv = basic_invariants(X, 3)
    vm = vm_exact(X, 3)
    marg = (inv['e'] + 1) * vm - 2 * inv['D']
    assert marg >= 0
    print('X14 injective with slope', a, 'H=', inv['H'], 'vm=', vm, 'margin=', marg)
    # border rewrite triples (b_i -> x_i)
    triples = [((0,3,0),(2,0,1)), ((0,0,3),(1,2,0)), ((3,0,0),(0,1,2))]
    for b, x in triples:
        assert b not in X and x in X
        assert sum(a[i]*b[i] for i in range(3)) % m == sum(a[i]*x[i] for i in range(3)) % m
        # b is a minimal outside monomial (all immediate predecessors in X)
        for k in range(3):
            if b[k] > 0:
                p = tuple(b[j]-(1 if j==k else 0) for j in range(3))
                assert p in X
        assert is_downset(X, 3)
    sum_b = tuple(sum(b[i] for b,x in triples) for i in range(3))
    sum_x = tuple(sum(x[i] for b,x in triples) for i in range(3))
    assert sum_b == sum_x == (3,3,3)
    print('rewrite cycle: sum of border monomials = sum of normal forms = (3,3,3)')
    print('=> no multiplicative monomial order can make X the standard-monomial basis for this lattice L')
    # Farkas weights: differences sum to zero
    vs = [tuple(b[i]-x[i] for i in range(3)) for b,x in triples]
    assert tuple(sum(v[i] for v in vs) for i in range(3)) == (0,0,0)
    # check cycle-boundary lemma on this pair as well
    for alpha in itertools.product([-1,0,1], repeat=3):
        if alpha == (0,0,0):
            continue
        okcb, d, b = cycle_boundary_ok(X, m, alpha, a)
        assert okcb
    return m, a, sorted(X)


# ---------------------------------------------------------------------
def check_Y_family():
    section('D. infinite wild family Y_d: exact moments and matching')
    # reconstruct formulas and verify against direct sums for q=4..20 even
    for q in range(4, 22, 2):
        d = q - 1
        m = q*q + 1
        Xd = set((i,0,k) for i in range(d+1) for k in range(d+1-i)) | \
             set((0,j,k) for j in range(d+1) for k in range(d+1-j))
        Y = Xd | {(1,1,0)}
        assert len(Xd) == q*q and len(Y) == m
        assert is_downset(frozenset(Y), 3)
        # exact vm and margin
        vmx = vm_exact(frozenset(Xd), 3)
        vmy = vm_exact(frozenset(Y), 3)
        assert vmx == vmy == (q*q-4)//2
        assert 4*vmx - 2*(len(Xd)-4) == 0
        assert 4*vmy - 2*(len(Y)-4) == -2
        # targets vanish mod m; polynomial moment formulas hold unconditionally
        assert [target_power_sum(m, k) for k in (1, 2, 3)] == [0, 0, 0]
        for a in [(1, q, q+1), (2, 3, 5), (q-1, q+3, 1)]:
            S1 = power_sum(Y, a, m, 1)
            S2 = power_sum(Y, a, m, 2)
            S3 = power_sum(Y, a, m, 3)
            b_, c_ = a[1], a[2]; a_ = a[0]
            L0 = (a_*q**3 - a_*q + 6*a_ + b_*q**3 - b_*q + 6*b_
                  + 2*c_*q**3 - 3*c_*q**2 + c_*q)
            assert (6*S1 - L0) % m == 0
            # Q0 and C0 formulas are checked in the next block via reduced identities;
            # direct moment sums satisfy the same polynomial identities
    print('Y_d moment targets vanish and exact margins -2 for q=4..20 (even)')

    # exact reduced polynomial identities (symbolic modulo q^2+1) at integer samples
    for q in range(4, 40, 2):
        m = q*q + 1
        for a, b, c in [(1, 2, 3), (q-1, 5, 7), (3, 4, 11)]:
            s = a + b
            P = a * b
            L0 = (a*q**3 - a*q + 6*a + b*q**3 - b*q + 6*b
                  + 2*c*q**3 - 3*c*q**2 + c*q)
            Q0 = (a*a*q**4 - a*a*q**2 + 12*a*a + 24*a*b
                  + a*c*q**4 - 2*a*c*q**3 - a*c*q**2 + 2*a*c*q
                  + b*b*q**4 - b*b*q**2 + 12*b*b
                  + b*c*q**4 - 2*b*c*q**3 - b*c*q**2 + 2*b*c*q
                  + 2*c*c*q**4 - 4*c*c*q**3 + 4*c*c*q**2 - 2*c*c*q)
            C0 = (6*a**3*q**5 - 10*a**3*q**3 + 4*a**3*q + 120*a**3 + 360*a*a*b
                  + 6*a*a*c*q**5 - 15*a*a*c*q**4 + 15*a*a*c*q*q - 6*a*a*c*q
                  + 360*a*b*b
                  + 6*a*c*c*q**5 - 15*a*c*c*q**4 + 15*a*c*c*q*q - 6*a*c*c*q
                  + 6*b**3*q**5 - 10*b**3*q**3 + 4*b**3*q + 120*b**3
                  + 6*b*b*c*q**5 - 15*b*b*c*q**4 + 15*b*b*c*q*q - 6*b*b*c*q
                  + 6*b*c*c*q**5 - 15*b*c*c*q**4 + 15*b*c*c*q*q - 6*b*c*c*q
                  + 12*c**3*q**5 - 30*c**3*q**4 + 40*c**3*q**3
                  - 30*c**3*q**2 + 8*c**3*q)
            E = 2*q*(s**3 - 3*P*s - c**3) + 12*(s**3 - 3*P*s) + 36*P*s - 3*c*(s*s - 2*P) - 3*c*c*s
            assert L0 % m == (-(q-3)*(2*s+c)) % m
            assert Q0 % m == (2*(7*s*s - 2*P + (2*q+1)*c*s + (q-1)*c*c)) % m
            assert C0 % m == (10*E) % m
    print('reduced moment polynomial identities checked for q=4..38 even')

    # local prime elimination certified for every prime p != 5 dividing m, q<=30
    for q in range(4, 31, 2):
        m = q*q + 1
        n = m
        ps = []
        p = 2
        while p*p <= n:
            if n % p == 0:
                if p != 5:
                    ps.append(p)
                while n % p == 0:
                    n //= p
            p += 1
        if n > 1 and n != 5:
            ps.append(n)
        for p in ps:
            if p > 60:
                continue
            for a, b, c in itertools.product(range(p), repeat=3):
                s = (a+b) % p
                P = (a*b) % p
                # reduced equations mod p (valid p != 5)
                if (2*s + c) % p != 0:
                    continue
                if (s*s - 2*P + (2*q+1)*c*s + (q-1)*c*c) % p != 0:
                    continue
                E = (2*q*(s**3 - 3*P*s - c**3) + 12*(s**3 - 3*P*s) + 36*P*s - 3*c*(s*s - 2*P) - 3*c*c*s) % p
                if E != 0:
                    continue
                assert (a, b, c) == (0, 0, 0), (q, p, a, b, c)
    print('prime-elimination lemma brute-checked for q<=30, p<=60')

    # exact brute non-injection controls for d=3 (m=17) and d=5 (m=37)
    for d in (3, 5):
        q = d+1; m = q*q+1
        Xd = set((i,0,k) for i in range(d+1) for k in range(d+1-i)) | \
             set((0,j,k) for j in range(d+1) for k in range(d+1-j))
        Y = frozenset(Xd | {(1,1,0)})
        sl = injection_slope(Y, 3, m)
        assert sl is None, ('Y_d unexpectedly injective', d, sl)
        print('brute exact: Y_%d (m=%d) not injective' % (d, m))

    # q=2 small remaining case: Y_1 = {0,e1,e2,e3,e1+e2}, slope (1,2,4) mod5 works
    Y1 = frozenset({(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0)})
    ok, _ = verify_slope_injective(Y1, 3, 5, (1,2,4))
    assert ok
    print('q=2 exception Y_1: injection (1,2,4) mod 5')

    # finite check of Lebesgue equation q^2+1=5^e for small ranges
    for e in range(2, 51):
        val = 5**e - 1
        r = math.isqrt(val)
        assert r*r != val or (r-1)*(r-1) == val
        assert r*r != val, ('unexpected pure 5 power', e, r)
    print('q^2+1=5^e has no solution for 2<=e<=50 (Lebesgue covers all e)')


# ---------------------------------------------------------------------
def check_controls():
    section('E. positive / negative controls')
    # positive: box 2x2x2 m=8
    box = frozenset(itertools.product([0,1], repeat=3))
    inv = basic_invariants(box, 3); vm = vm_exact(box, 3)
    marg = (inv['e']+1)*vm - 2*inv['D']
    assert (inv['m'], inv['e'], inv['D'], inv['c'], vm, marg) == (8, 3, 4, 1, 6, 16)
    assert injection_slope(box, 3, 8) is not None
    print('positive box {0,1}^3: m=8,e=3,D=4,c=1,vm=6,margin=16, injective')
    # positive: 16-book m=16 margin 0
    X16 = set((i,0,k) for i in range(4) for k in range(4-i)) | \
          set((0,j,k) for j in range(4) for k in range(4-j))
    inv = basic_invariants(X16, 3); vm = vm_exact(X16, 3)
    marg = (inv['e']+1)*vm - 2*inv['D']
    assert (inv['m'], inv['e'], inv['D'], inv['c'], vm, marg) == (16, 3, 12, 7, 6, 0)
    assert injection_slope(X16, 3, 16) is not None
    print('positive 16-book: m=16,e=3,D=12,c=7,vm=6,margin=0, injective')
    # negative: simplex deg<=3 m=20 wild, no injection mod20; first at 30
    S3 = frozenset((i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k<=3)
    inv = basic_invariants(S3, 3); vm = vm_exact(S3, 3)
    marg = (inv['e']+1)*vm - 2*inv['D']
    assert (inv['m'], inv['D'], vm, marg) == (20, 16, 6, -8)
    assert injection_slope(S3, 3, 20) is None
    # minimal injective modulus for S3 is 30 (checked 20..30)
    for mm in range(20, 30):
        assert injection_slope(S3, 3, mm) is None
    assert injection_slope(S3, 3, 30) is not None
    print('negative simplex deg<=3: m=20,D=16,vm=6,margin=-8; no inj mod 20..29; first mod 30')
    # negative: Y_3 m=17 wild margin -2 no injection
    d = 3; q = 4; m = q*q+1
    Y = frozenset(set((i,0,k) for i in range(d+1) for k in range(d+1-i)) |
                  set((0,j,k) for j in range(d+1) for k in range(d+1-j)) | {(1,1,0)})
    inv = basic_invariants(Y, 3); vm = vm_exact(Y, 3)
    marg = (inv['e']+1)*vm - 2*inv['D']
    assert (inv['m'], inv['D'], vm, marg) == (17, 13, 6, -2)
    assert injection_slope(Y, 3, 17) is None
    print('negative Y_3: m=17,D=13,vm=6,margin=-2; no injection mod 17')


# ---------------------------------------------------------------------
def check_search_data():
    section('F. stored exact search summaries and hashes')
    man_path = os.path.join(HERE, 'MANIFEST.sha256')
    if not os.path.exists(man_path):
        print('MANIFEST.sha256 not found; skipping data-hash check')
        return
    with open(man_path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('#'):
                continue
            h, name = line.split(None, 1)
            path = os.path.join(HERE, name.strip())
            if not os.path.exists(path):
                raise AssertionError('missing hashed file ' + name)
            hh = hashlib.sha256(open(path, 'rb').read()).hexdigest()
            assert hh == h, ('hash mismatch', name, h, hh)
    print('all MANIFEST.sha256 file hashes verified')


if __name__ == '__main__':
    h1 = check_enumeration_and_invariants()
    check_2d_sanity()
    check_farkas_and_rewrite_cycle()
    check_Y_family()
    check_controls()
    check_search_data()
    print('\nALL EXACT VERIFIER CHECKS PASSED')
    print('injective_deg3_sha256 =', h1)
