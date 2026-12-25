#!/usr/bin/env python3
"""Exact integer verifier for the Type-I eta=2 equality classification.

Theorem verified (with the analytic reductions recorded in REPORT.md):
Let q>=3, e<m, and let E be a proper S-ideal of split type (Type I) with
eta(E)>=2 and r(E)<e. Then H_margin=2 can occur only with eta=2 and
S having Kunz vector K3=(0,3,3,1,1,1,2,2) (m=8) or
K4=(0,3,3,3,1,1,1,1,2,2,2) (m=11).  Both occur (witness boundaries below).

All arithmetic is exact Python integer arithmetic; no floating point.
"""
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def valid_kunz(k):
    m = len(k)
    if k[0] != 0 or any(k[r] < 1 for r in range(1, m)):
        return False
    for a in range(1, m):
        for b in range(1, m):
            r = (a + b) % m
            carry = 1 if a + b >= m else 0
            if k[r] > k[a] + k[b] + carry:
                return False
    return True


def s_from_k(k):
    """Number of decomposable nonzero Apery residues (R)."""
    m = len(k)
    w = [0] + [k[r] * m + r for r in range(1, m)]
    dec = set()
    for a in range(1, m):
        for b in range(a, m):
            s = w[a] + w[b]
            r = s % m
            if r != 0 and w[r] == s:
                dec.add(r)
    return len(dec)


def maxN_U(Uset, m):
    """max_{2<=a<b<=m} N_I(a,b), exact from Type I formula."""
    U = sorted(Uset)
    best = -1
    arg = None
    for a in range(2, m + 1):
        Ba = [j for j in U if j < a]
        for b in range(a + 1, m + 1):
            Bb = [j for j in U if j < b]
            Bbs = set(Bb)
            h = b - a
            overlap = sum(1 for j in Ba if j + h in Bbs)
            tau = 1 if h in Bbs else 0
            N = len(Ba) + len(Bb) - overlap - tau
            if N > best:
                best = N
                arg = (a, b)
    return best, arg


def stats_from_k(k):
    m = len(k)
    assert valid_kunz(k)
    w = [0] + [k[r] * m + r for r in range(1, m)]
    M = max(w)
    c = M - m + 1
    q = (c + m - 1) // m
    assert q == max(k)
    rho = q * m - c
    s = s_from_k(k)
    e = m - s
    g = sum(k[1:])
    ell = c - g
    W = e * ell - c
    D_q = sum(q - k[r] for r in range(1, m))
    return dict(m=m, k=list(k), w=w, c=c, q=q, rho=rho, s=s, e=e,
                g=g, ell=ell, W=W, D_q=D_q)


def ideal_stats(st, lam):
    """Ideal invariants and type classification from Apery boundary lambda."""
    m = st['m']
    w = st['w']
    assert len(lam) == m and lam[0] >= 1 and all(x >= 0 for x in lam)
    cvec = [w[i] + lam[i] * m for i in range(m)]
    for i in range(m):
        for j in range(1, m):
            assert cvec[i] + w[j] >= cvec[(i + j) % m]
    delta = sum(lam)
    alpha = max(0, max(cvec) - max(w))
    r = 0
    for i in range(m):
        minimal = True
        for j in range(1, m):
            if cvec[i] - w[j] >= cvec[(i - j) % m]:
                minimal = False
                break
        if minimal:
            r += 1
    eta = st['ell'] + alpha - delta
    H = (st['e'] + 1) * (st['ell'] + eta) - 2 * st['c']
    cT = st['c'] + alpha
    low_res = []
    for i in range(m):
        x = cvec[i]
        while x < cT:
            low_res.append(i)
            x += m
    assert len(low_res) == eta
    typ = ('II' if len(low_res) >= 2 and len(set(low_res)) == 1
           else ('I' if len(set(low_res)) == len(low_res) else '?'))
    return dict(r=r, delta=delta, alpha=alpha, eta=eta, Hm=H, type=typ,
                cvec=cvec)


def main():
    cert = {}

    # ---- Parameter reduction (analytic inequalities checked by enumeration) ----
    ue_pairs = []
    for u in range(2, 6):
        for e in range(u + 1, 7):
            if e * (u - 1) <= 7 * u - 9:
                ue_pairs.append((u, e))

    arith_rows = 0
    patterns = 0
    rows_H_le_2 = []
    bad = []

    for (u, e) in ue_pairs:
        if e == 3:
            assert u == 2
            qs = [3, 4]
        else:
            Acoef = (u - 1) * (e - 3)
            rhs = 2 - 2 * (e + 1) + 2 * u * (e - 1)
            qmax = rhs // Acoef
            qs = list(range(3, qmax + 1))
        for q in qs:
            Cval = (u - 1) * (e - 3) * q + 2 * (e + 1) - 2 * u * (e - 1)
            assert Cval <= 2
            for s in range(1, 2 * u):
                m = e + s
                for rho in range(0, m - 1):
                    for t in range(0, min(u, rho) + 1):
                        lamv = max(0, 2 * t - rho)
                        Nmax = min(m - 2, 2 * u - lamv)
                        if Nmax <= s:
                            continue
                        BD = u * (q - 1) + rho - t
                        ell_b = q + BD - rho
                        c_b = q * m - rho
                        H2_b = (e + 1) * (ell_b + 2) - 2 * c_b
                        if H2_b > 2:
                            continue
                        arith_rows += 1
                        assert H2_b + (e + 1) >= 3, (u, e, q, s, rho, t, H2_b)
                        T = set(range(m - rho, m)) if rho > 0 else set()
                        for U in combinations(range(1, m), u):
                            Us = set(U)
                            if len(Us & T) != t:
                                continue
                            k = [0] * m
                            for j in range(1, m):
                                if j in Us:
                                    k[j] = 1
                                elif j in T:
                                    k[j] = q - 1
                                else:
                                    k[j] = q
                            qidx = [j for j in range(1, m) if k[j] == q]
                            if not qidx or max(qidx) != m - 1 - rho:
                                continue
                            patterns += 1
                            Dq = sum(q - k[j] for j in range(1, m))
                            assert Dq == BD
                            sk = s_from_k(k)
                            ee = m - sk
                            ellx = q + Dq - rho
                            cx = q * m - rho
                            H2 = (ee + 1) * (ellx + 2) - 2 * cx
                            if H2 <= 2:
                                maxN, arg = maxN_U(Us, m)
                                rec = {
                                    'k': k, 'm': m, 'U': sorted(U),
                                    'valid_kunz': valid_kunz(k),
                                    'actual_s': sk, 'actual_e': ee,
                                    'H2': H2, 'maxN': maxN,
                                    'argmax_low_levels': arg,
                                    'assumed_params': [u, e, q, s, rho, t]
                                }
                                rows_H_le_2.append(rec)
                                if maxN > sk:
                                    bad.append(rec)

    expected_bad_k = [
        [0, 3, 3, 1, 1, 1, 2, 2],
        [0, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2],
    ]
    bad_sorted = sorted(bad, key=lambda z: (z['m'], z['k']))
    assert len(bad_sorted) == 2, bad_sorted
    assert [r['k'] for r in bad_sorted] == expected_bad_k
    assert all(r['valid_kunz'] for r in bad_sorted)
    assert all(r['H2'] == 2 for r in bad_sorted)
    assert all(r['maxN'] > r['actual_s'] for r in bad_sorted)

    cert['parameter_reduction'] = {
        'ue_pairs': [list(x) for x in ue_pairs],
        'arithmetic_rows_H2b_le_2': arith_rows,
        'pattern_rows_checked': patterns,
        'actual_H_le_2_rows': len(rows_H_le_2),
        'bad_rows': len(bad_sorted),
    }
    cert['all_actual_H_le_2_rows'] = rows_H_le_2
    cert['bad_rows'] = bad_sorted

    witnesses = [
        ((0, 3, 3, 1, 1, 1, 2, 2), (3, 0, 0, 0, 1, 0, 0, 0)),
        ((0, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2),
         (3, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0)),
    ]
    wit_out = []
    for k, lam in witnesses:
        st = stats_from_k(k)
        dat = ideal_stats(st, lam)
        assert dat['type'] == 'I'
        assert dat['eta'] == 2 and dat['r'] < st['e']
        assert dat['Hm'] == 2
        wit_out.append({
            'm': st['m'], 'k': st['k'], 'lambda': list(lam),
            'q': st['q'], 'rho': st['rho'], 'e': st['e'], 's': st['s'],
            'ell': st['ell'], 'c': st['c'], 'D_q': st['D_q'],
            'r': dat['r'], 'delta': dat['delta'], 'alpha': dat['alpha'],
            'eta': dat['eta'], 'H_margin': dat['Hm'], 'type': dat['type']
        })
    cert['equality_witnesses'] = wit_out

    # e=2 sanity checks (analytic proof in report)
    m3_checked = 0
    for q in range(3, 9):
        for k1 in range(1, q + 1):
            for k2 in range(1, q + 1):
                if max(k1, k2) != q:
                    continue
                k = [0, k1, k2]
                if not valid_kunz(k):
                    continue
                m3_checked += 1
                assert not (k1 == 1 and q >= 3)
    cert['e2_m3_sanity'] = {'q_range': [3, 8], 'valid_rows': m3_checked}

    # e=3,u=2,q=5 sanity: all reconstructed patterns have R empty
    q = 5
    u, e = 2, 3
    tested = 0
    for s in range(1, 2 * u):
        m = e + s
        for rho in range(0, m - 1):
            for t in range(0, min(u, rho) + 1):
                lamv = max(0, 2 * t - rho)
                if min(m - 2, 2 * u - lamv) <= s:
                    continue
                BD = u * (q - 1) + rho - t
                ell_b = q + BD - rho
                c_b = q * m - rho
                H2_b = (e + 1) * (ell_b + 2) - 2 * c_b
                if H2_b > 2:
                    continue
                T = set(range(m - rho, m)) if rho > 0 else set()
                for U in combinations(range(1, m), u):
                    Us = set(U)
                    if len(Us & T) != t:
                        continue
                    k = [0] * m
                    for j in range(1, m):
                        k[j] = 1 if j in Us else (q - 1 if j in T else q)
                    qmax_indices = [j for j in range(1, m) if k[j] == q]
                    if not qmax_indices or max(qmax_indices) != m - 1 - rho:
                        continue
                    tested += 1
                    assert s_from_k(k) == 0
    cert['e3u2_q5_sanity'] = {'patterns_tested': tested, 'all_R_empty': True}


    # e=3,u=2,q>=5 with possible extra deficit Dq>BD (which the finite
    # parameter reduction does not exclude): s=1,2 already give H2>2
    # analytically; for s=3,m=6, H2=4E-2rho with E=Dq-2(q-1).  H2<=2
    # forces E<=2.  For q>=6 all equality/validity conditions for the
    # affine entries q-d (d in 0..2) are independent of q, so q=5 and q=6
    # represent q=5 and all q>=6.  Enumerate all U and deficit triples.
    extra_checked = 0
    for q in (5, 6):
        for U in combinations(range(1, 6), 2):
            rest = [i for i in range(1, 6) if i not in U]
            for ds in __import__('itertools').product(range(0, 3), repeat=3):
                E = sum(ds)
                if E > 2 or 0 not in ds:
                    continue
                k = [0] * 6
                for i in U:
                    k[i] = 1
                for idx, d in zip(rest, ds):
                    k[idx] = q - d
                if min(k[1:]) < 1 or not valid_kunz(k):
                    continue
                extra_checked += 1
                stx = stats_from_k(k)
                # None may have actual e=3,s=3 (the assumed parameter row).
                assert not (stx['e'] == 3 and stx['s'] == 3), (q, U, ds, k)
    cert['e3u2_qge5_extra_deficit_check'] = {
        'q_representatives': [5, 6], 'valid_patterns_checked': extra_checked
    }

    with open(HERE / 'certificate_equal_typeI.json', 'w', encoding='utf-8') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print('ALL CHECKS PASSED')
    print('arithmetic_rows_H2b_le_2 =', arith_rows)
    print('pattern_rows_checked =', patterns)
    print('actual_H_le_2_rows =', len(rows_H_le_2))
    print('bad_rows =', [(r['m'], r['k'], r['H2'], r['maxN'], r['actual_s'])
                         for r in bad_sorted])


if __name__ == '__main__':
    main()
