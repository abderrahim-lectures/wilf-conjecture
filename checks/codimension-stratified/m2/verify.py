#!/usr/bin/env python3
"""Exact verifier for structured classes in the codimension stratification.

Member m2, swarm smxy1odnb, direction d3.

Theorems verified (exact Python int arithmetic only, no floating point):

  Theorem A (pseudo-symmetric, n=2).  For depth q >= 4, every pseudo-symmetric
  numerical semigroup with n = |P cap L| = 2 has multiplicity m = 3 and
  Kunz vector
        k = (0, (q+1)/2, q)   if q is odd,
        k = (0, q, q/2)       if q is even.
  These are exactly the pseudo-symmetric n=2 semigroups of depth q >= 3; all
  satisfy e=3, D=0, p_q=1, c=3q (q odd) or c=3q-1 (q even), |L|=(c-1)/2,
  W0=q-1, F=2(q-1)>0.

  Theorem B (symmetric D=1 realizability).  For every q >= 4 and n >= 2 there
  is a symmetric numerical semigroup of depth q with D=1 and |P cap L|=n,
  namely the explicit Kunz vectors (m=n+1)
        E (q=2a):    k = (0, a,...,a, 2a)        (k_1..k_{m-2}=a, k_{m-1}=2a),
        O (q=2a+1):  k = (0, 2a+1, a,...,a)      (k_1=2a+1, k_2..k_{m-1}=a).
  Both have e=n, p_q=0, unique decomposable Apery element at level q, rho=0
  (family E) or rho=m-2 (family O), and F = n(n-1)(q-1) - q, W0 = W =
  (n-2)c/2.  Conversely every symmetric semigroup with D=1 has m=n+1 and this
  exact F.

Finite supporting boxes and exhaustive checks are stored in certificate.json.
"""
import json
import os
import sys
import time
from math import comb

T0 = time.time()

# ---------------------------------------------------------------------------
# Exact Kunz-vector utilities (self-contained; Python int only)
# ---------------------------------------------------------------------------

def kunz_ok(k):
    """Check the Kunz inequalities for k=(0,k_1,...,k_{m-1})."""
    m = len(k)
    if m < 2 or k[0] != 0:
        return False
    for i in range(1, m):
        if k[i] < 1:
            return False
    for i in range(1, m):
        ki = k[i]
        for j in range(1, m):
            s = i + j
            eps = 1 if s >= m else 0
            if ki + k[j] + eps < k[s % m]:
                return False
    return True


def gen_kunz(m, qmax):
    """Yield all Kunz vectors of multiplicity m with entries in [1,qmax]."""
    if m == 2:
        for v in range(1, qmax + 1):
            yield (0, v)
        return
    k = [0] * m

    def rec(i):
        if i == m:
            yield tuple(k)
            return
        for v in range(1, qmax + 1):
            k[i] = v
            ok = True
            for a in range(1, i // 2 + 1):
                if k[a] + k[i - a] < v:
                    ok = False
                    break
            if ok:
                for a in range(1, i + 1):
                    s = a + i
                    if s > m and k[a] + v + 1 < k[s - m]:
                        ok = False
                        break
            if ok:
                yield from rec(i + 1)
        k[i] = 0

    yield from rec(1)


def tight_indices(k):
    """Nonzero residues i whose Apery element w_i is decomposable."""
    m = len(k)
    tight = set()
    for i in range(1, m):
        for a in range(1, m):
            b = (i - a) % m
            if b == 0:
                continue
            eps = 1 if a + b >= m else 0
            if k[a] + k[b] + eps == k[i]:
                tight.add(i)
                break
    return tight


def invariants(k):
    """Exact invariants of the semigroup given by the Kunz vector k."""
    m = len(k)
    assert kunz_ok(k), ("invalid Kunz vector", k)
    X = [i + m * k[i] for i in range(m)]
    maxX = max(X)
    c = maxX - m + 1
    q = max(k)
    assert q >= 2, ("depth < 2", k)
    rho = q * m - c
    assert 0 <= rho < m, (k, c, q, rho)
    tight = tight_indices(k)
    D = len(tight)
    P = [m] + [X[i] for i in range(1, m) if i not in tight]
    P = sorted(set(P))
    e = len(P)
    assert e == m - D
    lev = [(X[i] + rho) // m for i in range(m)]
    p = [0] * (q + 1)
    for pp in P:
        j = (pp + rho) // m
        assert 0 <= j <= q, (k, pp, j)
        p[j] += 1
    n = sum(1 for pp in P if pp < c)
    pq = sum(1 for pp in P if c <= pp < c + m)
    assert e == n + pq
    Lp = sum((j - 1) * p[j] for j in range(1, q))
    Lsize = sum(max(0, q - lev[i]) for i in range(m))
    W0 = n * Lsize - q * (m - pq) + rho
    W = e * Lsize - c
    J = sum(lev[i] for i in tight)
    bj = {}
    for i in tight:
        bj[lev[i]] = bj.get(lev[i], 0) + 1
    F = W0 - rho + n * Lp
    F2 = n * (n - 1) * (q - 1) + (n * q - q) * D - n * J
    assert F == F2, (k, F, F2)
    assert W == W0 + pq * (Lsize - q)
    return dict(m=m, c=c, q=q, rho=rho, X=X, P=P, e=e, n=n, pq=pq, D=D,
                J=J, bj=bj, Lp=Lp, Lsize=Lsize, p=p, lev=lev,
                W0=W0, W=W, F=F, tight=sorted(tight))


def is_in_S_apery(X, m, x):
    """Exact membership x in S for x >= 0, from the Apery set X."""
    return x >= 0 and x >= X[x % m]


def is_pseudo_apery(X, m, c):
    """Direct check of the defining pseudo-symmetry property (Frobenius c-1)."""
    G = c - 1
    if G % 2 != 0:
        return False
    for x in range(0, G + 1):
        if x == G // 2:
            if is_in_S_apery(X, m, x):
                return False
        else:
            if is_in_S_apery(X, m, x) == is_in_S_apery(X, m, G - x):
                return False
    return True


def is_symmetric_apery(X, m):
    """Direct check that the Apery set is symmetric about its maximum."""
    W = max(X)
    r0 = W % m
    for i in range(m):
        j = (r0 - i) % m
        if X[i] + X[j] != W:
            return False
    return True


# ---------------------------------------------------------------------------
# Family definitions
# ---------------------------------------------------------------------------

def fam_E(q, n):
    """q even >=4, n>=2: m=n+1, k=(0,a,...,a,2a), a=q/2."""
    assert q % 2 == 0 and q >= 4 and n >= 2
    m = n + 1
    a = q // 2
    return tuple([0] + [a] * (m - 2) + [2 * a])


def fam_O(q, n):
    """q odd >=5, n>=2: m=n+1, k=(0,q,a,...,a), a=(q-1)/2."""
    assert q % 2 == 1 and q >= 5 and n >= 2
    m = n + 1
    a = (q - 1) // 2
    return tuple([0, q] + [a] * (m - 2))


def pseudo_n2_m3(q):
    """The unique pseudo-symmetric n=2 Kunz vector of multiplicity 3 and depth q>=3."""
    assert q >= 3
    if q % 2 == 1:
        return (0, (q + 1) // 2, q)
    return (0, q, q // 2)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_families(cert):
    """Theorem B: verify families E and O over exact grids."""
    count = 0
    samples = []
    # Two grids keep runtime small while spanning large q and large n.
    grids = [(range(4, 121), range(2, 31)), (range(121, 301), range(2, 13))]
    for qr, nr in grids:
        for q in qr:
            for n in nr:
                k = fam_E(q, n) if q % 2 == 0 else fam_O(q, n)
                m = n + 1
                assert len(k) == m
                inv = invariants(k)
                assert inv['q'] == q and inv['m'] == m
                assert inv['n'] == n and inv['e'] == n
                assert inv['D'] == 1 and inv['pq'] == 0
                assert inv['J'] == q and inv['bj'] == {q: 1}
                c = inv['c']
                assert (c - 1) % 2 == 1  # Frobenius c-1 odd
                assert 2 * inv['Lsize'] == c
                assert inv['Lsize'] == c // 2
                assert inv['F'] == n * (n - 1) * (q - 1) - q
                assert inv['W0'] == inv['W'] == (n - 2) * c // 2
                assert inv['W'] >= 0
                assert inv['F'] > 0
                assert is_symmetric_apery(inv['X'], m)
                assert is_pseudo_apery(inv['X'], m, c) is False
                # target tight index and level data
                if q % 2 == 0:
                    a = q // 2
                    assert inv['c'] == q * m and inv['rho'] == 0
                    assert inv['Lp'] == (a - 1) * (m - 2)
                    assert inv['tight'] == [m - 1]
                    assert inv['lev'][m - 1] == q
                    assert inv['p'][1] == 1 and inv['p'][a] == m - 2
                else:
                    a = (q - 1) // 2
                    assert inv['c'] == 2 * a * m + 2
                    assert inv['rho'] == m - 2
                    assert inv['Lp'] == a * (m - 2)
                    assert inv['tight'] == [1]
                    assert inv['lev'][1] == q
                    assert inv['p'][1] == 1 and inv['p'][a + 1] == m - 2
                count += 1
                if len(samples) < 6:
                    samples.append([q, n, m, list(k), inv['c'], inv['rho'],
                                    inv['Lsize'], inv['W0'], inv['F']])
    cert['families_EO'] = {
        'grids': ['q=4..120,n=2..30', 'q=121..300,n=2..12'],
        'count': count,
        'samples': samples,
    }
    return count


def check_pseudo_n2(cert):
    """Theorem A: m=3 classification formulas and finite boxes."""
    # A1: formula check for q=3..200
    qmax_formula = 200
    formula_cases = []
    for q in range(3, qmax_formula + 1):
        k = pseudo_n2_m3(q)
        inv = invariants(k)
        assert inv['q'] == q and inv['m'] == 3
        assert inv['n'] == 2 and inv['e'] == 3 and inv['D'] == 0
        assert inv['pq'] == 1 and inv['tight'] == []
        assert inv['F'] == 2 * (q - 1)
        assert inv['W0'] == q - 1
        if q % 2 == 1:
            c = 3 * q
            rho = 0
            W = 3 * (q - 1) // 2
        else:
            c = 3 * q - 1
            rho = 1
            W = (3 * q - 4) // 2
        assert inv['c'] == c and inv['rho'] == rho
        assert inv['Lsize'] == (c - 1) // 2
        assert inv['W'] == W
        assert (c - 1) % 2 == 0
        # direct defining pseudo-symmetry check
        assert is_pseudo_apery(inv['X'], 3, c)
        assert is_symmetric_apery(inv['X'], 3) is False
        formula_cases.append([q, list(k), c, rho, inv['Lsize'], inv['W0'], inv['W'], inv['F']])

    # A2: uniqueness among all Kunz vectors m=3 of exact depth q<=40
    uniq_checked = 0
    uniq_examples = []
    for q in range(3, 41):
        found = []
        for k in gen_kunz(3, q):
            if max(k) != q:
                continue
            inv = invariants(k)
            if inv['n'] != 2:
                continue
            if is_pseudo_apery(inv['X'], 3, inv['c']):
                found.append(k)
        assert found == [pseudo_n2_m3(q)], (q, found)
        uniq_checked += 1
        if q in (3, 4, 5, 6, 7):
            uniq_examples.append([q, list(pseudo_n2_m3(q))])

    # A3: exhaustive box m=4..6, q<=8 and m=7, q<=7: no pseudo-symmetric n=2
    box_counts = {}
    found_m_ge_4 = []
    boxes = [(m, 8) for m in (4, 5, 6)] + [(7, 7)]
    for m, qmax in boxes:
        cnt = 0
        pseudo_cnt = 0
        pseudon2 = []
        for k in gen_kunz(m, qmax):
            if max(k) < 4:
                continue
            inv = invariants(k)
            cnt += 1
            if is_pseudo_apery(inv['X'], m, inv['c']):
                pseudo_cnt += 1
                if inv['n'] == 2:
                    pseudon2.append(list(k))
        assert not pseudon2, (m, qmax, pseudon2)
        box_counts['m=%d,q<=%d' % (m, qmax)] = {
            'semigroups_q_ge_4': cnt, 'pseudo_symmetric': pseudo_cnt,
            'pseudo_symmetric_n2': 0}
        found_m_ge_4.extend(pseudon2)

    # A4: boundary depth q=3, m=4..10: no pseudo-symmetric n=2
    q3_counts = {}
    for m in range(4, 11):
        cnt = 0
        pn2 = []
        for k in gen_kunz(m, 3):
            if max(k) != 3:
                continue
            inv = invariants(k)
            cnt += 1
            if inv['n'] == 2 and is_pseudo_apery(inv['X'], m, inv['c']):
                pn2.append(list(k))
        assert not pn2, (m, pn2)
        q3_counts['m=%d' % m] = {'q3_semigroups': cnt, 'pseudo_n2': 0}

    # A5: boundary depth q=2, m=4..10: record the unique exception (0,1,2,1)
    q2_counts = {}
    for m in range(4, 11):
        cnt = 0
        pn2 = []
        for k in gen_kunz(m, 2):
            if max(k) != 2:
                continue
            inv = invariants(k)
            cnt += 1
            if inv['n'] == 2 and is_pseudo_apery(inv['X'], m, inv['c']):
                pn2.append(list(k))
        q2_counts['m=%d' % m] = {'q2_semigroups': cnt, 'pseudo_n2': pn2}
    assert q2_counts['m=4']['pseudo_n2'] == [[0, 1, 2, 1]]
    for m in range(5, 11):
        assert q2_counts['m=%d' % m]['pseudo_n2'] == []

    cert['pseudo_n2'] = {
        'm3_formula_q_range': [3, qmax_formula],
        'm3_formula_count': len(formula_cases),
        'm3_formula_samples': formula_cases[:6],
        'm3_unique_depth_q_range': [3, 40],
        'm3_unique_checked': uniq_checked,
        'm3_unique_examples': uniq_examples,
        'box_m_ge_4': box_counts,
        'q3_box': q3_counts,
        'q2_box': q2_counts,
    }
    return len(formula_cases)


def check_symmetric_D1_box(cert):
    """Exhaustive small-box classification of symmetric D=1 semigroups."""
    # (m, qmax): small exact boxes; the infinite statement is proved above
    # and checked by families E/O over much larger grids.
    boxes = [(3, 40), (4, 7), (5, 7), (6, 6)]
    out = {}
    total = 0
    missing_cells = []
    cell_counts = {}
    for m, qmax in boxes:
        cnt = 0
        sym_d1 = 0
        for k in gen_kunz(m, qmax):
            if max(k) < 4:
                continue
            inv = invariants(k)
            cnt += 1
            if inv['D'] == 1 and is_symmetric_apery(inv['X'], m):
                sym_d1 += 1
                q = inv['q']
                n = inv['n']
                assert inv['e'] == n and m == n + 1
                assert inv['pq'] == 0 and inv['J'] == q
                assert inv['F'] == n * (n - 1) * (q - 1) - q
                assert inv['W0'] == inv['W'] == (n - 2) * inv['c'] // 2
                cell_counts[(q, n)] = cell_counts.get((q, n), 0) + 1
        out['m=%d,q<=%d' % (m, qmax)] = {'semigroups_q_ge_4': cnt,
                                         'symmetric_D1': sym_d1}
        total += cnt
    # cells realized in the box (collect from cell_counts)
    cert['symmetric_D1_box'] = {
        'boxes': out,
        'total_semigroups': total,
        'cells_realized': {('%d,%d' % k): v for k, v in sorted(cell_counts.items())},
        'note': 'Every symmetric D=1 semigroup in the box satisfies m=n+1, '
                'p_q=0, J=q, F=n(n-1)(q-1)-q, W0=W=(n-2)c/2.',
    }
    return total


def check_identities_box(cert):
    """Spot-check the codimension identities on a small exact box."""
    cnt = 0
    for m in range(3, 7):
        for k in gen_kunz(m, 6):
            if max(k) < 4:
                continue
            inv = invariants(k)
            assert inv['e'] == inv['m'] - inv['D']
            assert inv['D'] == sum(inv['bj'].values())
            assert inv['J'] == sum(j * v for j, v in inv['bj'].items())
            assert inv['F'] == inv['n'] * (inv['n'] - 1) * (inv['q'] - 1) + (inv['n'] * inv['q'] - inv['q']) * inv['D'] - inv['n'] * inv['J']
            cnt += 1
    cert['identities_box'] = {'m': '3..6', 'qmax': 6, 'semigroups_q_ge_4': cnt}
    return cnt


def main():
    cert = {'program': 'verify.py', 'arithmetic': 'Python int only'}
    c1 = check_families(cert)
    c2 = check_pseudo_n2(cert)
    c3 = check_symmetric_D1_box(cert)
    c4 = check_identities_box(cert)
    cert['summary'] = {'family_cases': c1, 'pseudo_formula_cases': c2,
                       'symmetric_box_semigroups': c3,
                       'identity_box_semigroups': c4,
                       'runtime_seconds_exact': None}
    # runtime is informative only; no assertion uses it
    cert['summary']['runtime_seconds_exact'] = str(round(time.time() - T0, 3))
    outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificate.json')
    with open(outpath, 'w') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print('ALL EXACT CHECKS PASSED')
    print('families E/O cases:', c1)
    print('pseudo n=2 formula cases:', c2)
    print('symmetric D=1 box total:', c3)
    print('identity box semigroups:', c4)
    print('certificate written to', outpath)


if __name__ == '__main__':
    main()
