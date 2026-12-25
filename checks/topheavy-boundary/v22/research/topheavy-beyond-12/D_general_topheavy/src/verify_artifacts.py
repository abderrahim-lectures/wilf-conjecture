#!/usr/bin/env python3
"""Exact re-runnable verifier for saved artifacts of the general top-heavy
obstruction package.  Exact Python int/Fraction arithmetic only.

Usage: verify_artifacts.py [--full]
  default (saved-only): verifies saved JSON certificates, hashes, witness
    reconstructions from definitions, and prop62 saved output hashes;
    it also regenerates the fast Kunz box hashes.
  --full: additionally re-runs enumerate_controls.py (all 106,978 invariants,
    condition tables) before verifying.
"""
import sys, os, json, hashlib, subprocess
from math import comb
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core
from enumerate_controls import Phi, multiset_bound, check_candidate_conditions
from verify_families import (family_S5, family_S6, family_P62,
                             assert_nonneg_shift, pconst, pvar, psub, padd,
                             pmul, pscale, main as families_main)

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.path.join(HERE, 'work')


def independent_invariants(m, X):
    """Recompute invariants from X by direct membership scanning (independent
    code path from core.invariants_from_apery)."""
    c = max(X) - m + 1
    def inS(x):
        return x >= 0 and x >= X[x % m]
    # S elements up to maxX
    maxX = max(X)
    sel = [x for x in range(0, maxX + 1) if inS(x)]
    # primitives: x in S\{0} not expressible as sum of two positive S elements
    P = []
    for x in sel:
        if x == 0:
            continue
        dec = False
        for a in range(1, x // 2 + 1):
            if inS(a) and inS(x - a):
                dec = True
                break
        if not dec:
            P.append(x)
    e = len(P)
    q = (c + m - 1) // m
    rho = q * m - c
    Lset = [x for x in sel if x < c]
    ell = len(Lset)
    n = sum(1 for p in P if p < c)
    alpha = [0] * (q + 1)
    p = [0] * (q + 1)
    alpha[0] = 1
    def lev(x):
        return (x + rho) // m
    # m is primitive
    lm = lev(m)
    if lm <= q - 1:
        p[lm] += 1
    elif lm == q:
        p[q] += 1
    Pset = set(P)
    for x in X[1:]:
        l = lev(x)
        if l <= q - 1:
            alpha[l] += 1
            if x in Pset:
                p[l] += 1
        elif l == q:
            if x in Pset:
                p[q] += 1
            else:
                alpha[q] += 1
        else:
            raise AssertionError("Apéry level > q")
    H = sum(alpha[:q]); dq = m - p[q]
    assert H + alpha[q] + p[q] == m and dq == H + alpha[q]
    ell_a = q + sum((q - i) * alpha[i] for i in range(1, q))
    assert ell_a == ell
    W0 = n * ell - q * dq + rho
    W = e * ell - c
    assert W == W0 + p[q] * (ell - q)
    delta = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    D0 = H - n
    A0 = (q - n) * D0 + q * alpha[q] - n * (n - 1 + delta)
    B0 = (q - 1) * D0 - (n + alpha[q]) * delta
    pmin, pmax, A0c, B0c, dc, D0c, Hc = core.criterion_interval(q, n, alpha[:q], p[:q], alpha[q])
    assert (A0, B0, delta, D0, H) == (A0c, B0c, dc, D0c, Hc)
    return dict(m=m, X=X, c=c, q=q, rho=rho, P=P, e=e, ell=ell, n=n,
                alpha=alpha, p=p, H=H, dq=dq, W0=W0, W=W,
                delta=delta, D0=D0, A0=A0, B0=B0, pmin=pmin, pmax=pmax)


def verify_kunz_witness(rec):
    m = rec['m']; k = rec['k']
    assert core.kunz_ok(m, list(k))
    X = core.kunz_to_apery(m, list(k))
    a = core.invariants_from_apery(m, X)
    b = independent_invariants(m, X)
    for key in ('c', 'q', 'rho', 'e', 'ell', 'n', 'alpha', 'p', 'H', 'dq', 'W0', 'W', 'delta', 'D0', 'A0', 'B0', 'pmin', 'pmax'):
        assert a[key] == b[key], (key, a[key], b[key])
        if key in rec:
            assert rec[key] == a[key], (key, rec.get(key), a[key])
    # check P and L via direct scan
    assert b['P'] == a['P']
    return True


def verify_gen_witness(rec):
    m = rec['m']; dels = rec['dels']
    gens = [m] + [m + d for d in dels]
    X = core.apery_from_gens(m, gens)
    assert X is not None and X == rec['X']
    a = core.invariants_from_apery(m, X)
    b = independent_invariants(m, X)
    for key in ('c', 'q', 'rho', 'e', 'ell', 'n', 'alpha', 'p', 'H', 'dq', 'W0', 'W', 'delta', 'D0'):
        assert a[key] == b[key], (key, a[key], b[key])
        if key in rec:
            assert rec[key] == a[key], (key, rec.get(key), a[key])
    return True


def main():
    full = '--full' in sys.argv
    if full:
        subprocess.run([sys.executable, os.path.join(HERE, 'src', 'enumerate_controls.py')], check=True)
    # regenerate fast Kunz box hashes (no invariants) and compare saved
    summ = json.load(open(os.path.join(WORK, 'controls_summary.json')))
    boxes = [('A', range(2, 8), 8), ('B', [8], 6)]
    total = 0
    for label, ms, qmax in boxes:
        h = hashlib.sha256()
        for m in ms:
            for k in core.gen_kunz(m, qmax):
                total += 1
                h.update((str(m) + ' ' + ' '.join(map(str, k)) + '\n').encode())
        assert h.hexdigest() == summ['box_' + label]['sha256']
    assert total == summ['total_valid_kunz']
    assert summ['invariants_count'] == total - 7  # seven q=1 semigroups skipped
    # Verify saved condition table consistency (all required necessary conditions zero violations)
    for name in ('A0_ge_1', 'A0_minus_B0_ge_1', 'I1', 'I2',
                 'alpha1_le_m_minus_rho', 'multiset_bounds',
                 'decomposable_multiset_capacity', 'additive_collision',
                 'delta_floor_bound'):
        assert summ['condition_violations'].get(name, 0) == 0, name
    assert summ['condition_violations']['D0_ge_1'] > 0
    assert summ['criterion_positive_N1_count'] == 0
    assert summ['random_sample']['cond_viol'] == {}
    assert summ['random_sample']['crit_pos_N1'] == 0
    # Verify witnesses from definitions
    w = summ['smallest_top_heavy']
    assert verify_kunz_witness(w)
    assert w['m'] == 3 and w['k'] == [0, 2, 4] and w['c'] == 12 and w['q'] == 4
    for qs, rec in summ['min_delta_by_q'].items():
        assert verify_kunz_witness(rec['v'])
        assert rec['delta'] == int(qs) // 2 - 1
    wc = summ['smallest_criterion_positive_topheavy']
    assert verify_kunz_witness(wc)
    assert wc['m'] == 3 and wc['k'] == [0, 5, 2] and wc['pmin'] <= wc['pmax']
    # formal witness for wc: p_q=0, rho=0 gives W=-1, WT=3
    q = wc['q']; n = wc['n']; alpha = wc['alpha']; p = wc['p']
    fd = core.formal_data(q, n, alpha[:q], p[:q], alpha[q], 0, 0)
    assert fd['W'] == -1 and fd['WT'] == 3 and fd['W0'] == -1
    # and the actual semigroup has rho=1, W=0 (checked above)
    assert wc['rho'] == 1 and wc['W'] == 0
    assert verify_gen_witness(summ['random_sample']['smallest_N1'])
    assert summ['random_sample']['smallest_N1']['m'] == 20
    # Verify refuted-candidate witnesses
    for name, rec in summ['refuted_candidate_first'].items():
        assert verify_kunz_witness(rec)
    # Verify prop62 saved outputs
    prop = json.load(open(os.path.join(WORK, 'prop62_summary.json')))
    for name, r in prop['runs'].items():
        line = r['line']
        path = os.path.join(WORK, 'prop62_%s.out' % name)
        txt = open(path).read().strip()
        assert txt == line
        assert hashlib.sha256((line + '\n').encode()).hexdigest() == r['sha256']
        assert 'realizations=0' in line
        parts = dict(x.split('=') for x in line.split()[1:])
        q = int(parts['q']); A = int(parts['A']); m = int(parts['m'])
        assert q in (4, 5, 6) and A == 4
        assert m == comb(A + q - 1, q - 1)
        assert int(parts['realizations']) == 0
        if name == 'q6_A4_all':
            assert int(parts['subsets']) == 9691375
        if name in ('q4_A4_all', 'q5_A4_all', 'q6_A4_all'):
            assert parts['mode'] == '0' and int(parts['lo']) == 1 and int(parts['hi']) == m - 1
        if name == 'q6_A4_restricted':
            assert parts['mode'] == '1' and int(parts['lo']) == (m + 1) // 2
    # Verify families scalar t1/A4 obstructions and polynomial certificate files
    fam = json.load(open(os.path.join(WORK, 'families_cert.json')))
    for name in ('S5', 'S6'):
        rec = fam['families'][name]
        d = family_S5(1) if name == 'S5' else family_S6(1)
        assert rec['t1'] == d
        fd = core.formal_data(d['q'], d['n'], d['alpha'][:d['q']], d['p_lower'], d['alpha_q'], 0, 0)
        assert fd['W'] == d['W'] < 0 <= fd['WT']
        assert fd['delta'] >= d['q'] // 2 - 1
        A = d['A']
        gap = (comb(A + 1, 2) - d['B']) * A - 12 * (comb(A + 2, 3) - d['C'] + comb(A + 1, 2))
        assert gap == rec['t1_additive_gap'] > 0
        # also check exact accepted printed gap = gap/12
        assert gap % 12 == 0
    p62 = fam['families']['P62']
    for q in (4, 5, 6):
        d = family_P62(q, 4)
        fd = core.formal_data(q, d['n'], d['alpha'][:q], d['p_lower'], d['alpha_q'], 0, 0)
        assert fd['W'] == d['W'] < 0 <= fd['WT']
        assert d['alpha'][2] == 0 and d['alpha'][q] == comb(4 + q - 2, q - 1)
    assert p62['q4_smallest_A4_gap'] == 13
    # Verify delta sharpness DP certificate (q=4..30) and equality witnesses
    dp = json.load(open(os.path.join(WORK, 'delta_sharpness.json')))
    for q in range(4, 31):
        rec = dp['dp'][str(q)]
        assert rec['min_cost'] == q // 2 - 1 and rec['bound'] == q // 2 - 1
        assert rec['r'] >= 2 and abs(q - rec['S']) <= rec['r'] - 1
        # verify the claimed cost matches the recorded level multiset
        used = set(lv for lv, n in rec['levels'] if n > 0)
        cost = sum(q - 1 - j for j in used if j <= q - 2)
        assert cost == rec['min_cost']
        assert sum(lv * n for lv, n in rec['levels']) == rec['S']
        assert sum(n for lv, n in rec['levels']) == rec['r']
    for qs in ('4', '5', '6', '7', '8'):
        rec = dp['sharp_semigroup_witnesses'][qs]
        assert rec['delta'] == int(qs) // 2 - 1
        assert verify_kunz_witness(rec)
    # Verify extra obstruction tests (N5 and (2.4)' on criterion-positive box + families)
    ex = json.load(open(os.path.join(WORK, 'obstructions_extra.json')))
    assert ex['criterion_positive_topheavy_tested'] == summ['criterion_positive_topheavy_q4plus']
    assert ex['n5_violations'] == 0 and ex['cap24_violations'] == 0
    assert all(r['n5'] and r['cap24'] for r in ex['formal_family_tests'])
    assert len(ex['formal_family_tests']) == 13
    print('VERIFY_ARTIFACTS PASSED')
    print('  boxes regenerated, total valid Kunz vectors =', total)
    print('  witnesses verified from definitions (Kunz + generators)')
    print('  prop62 exhaustive runs verified:', len(prop['runs']))
    print('  families saved certificates verified (S5,S6,P62)')
    print('  delta sharpness DP q=4..30 + equality witnesses q=4..8 verified')
    print('  extra obstruction tests (N5, cap24) verified on 98 signatures + 13 family members')
    print('  note: prop62 q=4,5,6 A=4 exhaustive runs are mode=0 (all Delta subsets of [1,m-1]); mode=1 restricted run also saved')
    return 0


if __name__ == '__main__':
    sys.exit(main())
