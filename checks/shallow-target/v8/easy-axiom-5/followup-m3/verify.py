#!/usr/bin/env python3
"""Exact-integer verifier for Easy-axiom V follow-up member m3.

Checks (all exact Python integers; no floats anywhere):
  L1  eta=1 exact formula  D(L0) = (e+r)ell - 2c + (r-3e+4) + (e+r-2)alpha
      against direct ideal enumeration in a small box, and A(L0) >= s+1 <=> r < e.
  T1  Theorem 1: q >= 3, eta = 1, r < e  =>  D := slack - 4(e-1) >= 1.
      Checked on every semigroup of the Kunz box m <= 7, q <= 4 and every L0.
  T2  Theorem 2: q = 2, eta = 1, L0 = m  =>  D = u(2m-s-u) - 3u - 2m + s + 4 >= 0,
      equality iff s = 0 and u = 1.  Checked for all q=2 semigroups m <= 12.
  R1  r = 1 structure: delta = alpha = b, eta = ell, slack = 2W + 2ell + (e-1)b.
  RH  restricted-H reduction identities: H_margin = H_1(S) + (e+1)(eta-1),
      u > s  =>  H_1(S) >= 2 (and >= 4 when q >= 3).
  INEQ algebraic inequality chain of Theorem 1 on an exact integer parameter grid.
  CEN raw census minima over the ideal box m<=5, q<=4, alpha<=3 (S4, H_margin).
Writes verify_certificate.json and prints ALL CHECKS PASSED.
"""
import json
from core import stats, ideal_stats, enum_kunz

def enum_lambda(st, gap):
    m = st['m']; w = st['w']; maxw = max(w)
    caps = [(maxw + gap - w[i]) // m for i in range(m)]
    if caps[0] < 1:
        return
    lam = [0]*m
    def rec(i):
        if i == m:
            yield tuple(lam); return
        hi = caps[0] if i == 0 else min(caps[i], lam[0])
        for v in range(1 if i == 0 else 0, hi+1):
            lam[i] = v
            yield from rec(i+1)
        lam[i] = 0
    yield from rec(0)

def eta1_rows(st):
    m = st['m']; k = st['k']; c = st['c']; ell = st['ell']; e = st['e']; s = st['s']
    H1 = (e+1)*(ell+1) - 2*c
    w = st['w']
    rows = []
    for L0 in range(2, m+1):
        A = sum(1 for i in range(1, L0) if k[i] == 1)
        if A <= s:
            continue
        r = m - A
        t = c - L0
        xs = None
        for q_ in range(m):
            x = w[q_]
            if x < t:
                x += ((t - x + m - 1)//m)*m
            if x == 0:
                x = m                     # x must be positive (E_x proper)
            if xs is None or x < xs:
                xs = x
        alpha = xs - t
        D = H1 + (e+r) + (r-1)*ell + (e+r-2)*alpha - 5*e + 3
        D2 = (e+r)*ell - 2*c + (r-3*e+4) + (e+r-2)*alpha
        assert D == D2, (D, D2)
        rows.append(dict(L0=L0, A=A, r=r, alpha=alpha, D=D))
    return rows

def main():
    cert = {}
    # ---------- L1: eta=1 formula against direct ideal enumeration ----------
    n_eta1 = 0; n_match = 0
    for m in range(3, 6):
        for k in enum_kunz(m, 4):
            st = stats(tuple(k)); e = st['e']; c = st['c']; ell = st['ell']; s = st['s']
            rows = eta1_rows(st)
            for lam in enum_lambda(st, 3):
                idat = ideal_stats(st, lam)
                if idat is None or idat['r'] == 0 or idat['r'] >= e or idat['eta'] != 1:
                    continue
                n_eta1 += 1
                alpha = idat['alpha']
                # unique x = E cap [0, c+alpha) : recover via boundary vector cvec
                cvec = idat['cvec']; w = st['w']; mm = st['m']
                x = min(cvec)                    # E = x + mN cap [c+alpha,inf) gives cvec residues
                # cvec[i] is least E element of residue i; the least positive one is x
                L0 = c + alpha - x
                A = sum(1 for i in range(1, L0) if st['k'][i] == 1)
                assert 2 <= L0 <= mm, (m, k, lam, L0)
                assert mm - A == idat['r'], (m, k, lam, mm-A, idat['r'])
                r = idat['r']
                Dpred = (e+r)*ell - 2*c + (r-3*e+4) + (e+r-2)*alpha
                Dact = idat['slack'] - 4*(e-1)
                assert Dpred == Dact, (m, k, lam, Dpred, Dact)
                n_match += 1
    cert['L1_eta1_ideals'] = n_eta1
    cert['L1_matches'] = n_match
    assert n_eta1 > 100 and n_match == n_eta1

    # ---------- T1, T2, delta-bound, q=1 on the Kunz box m<=7, q<=4 ----------
    nT1 = 0; minD_q3 = 10**9; minD_q1 = 10**9
    nT2m = 0; eqT2 = []
    n_delta = 0
    for m in range(2, 8):
        for k in enum_kunz(m, 4):
            st = stats(tuple(k)); e = st['e']; s = st['s']; q = st['q']
            rho = st['rho']; ell = st['ell']; u = sum(1 for i in range(1, m) if k[i] == 1)
            rows = eta1_rows(st)
            if q == 1:
                for row in rows:
                    assert row['D'] >= 0
                    minD_q1 = min(minD_q1, row['D'])
                continue
            for row in rows:
                L0 = row['L0']; A = row['A']; r = row['r']; D = row['D']; alpha = row['alpha']
                Dlt = ell - q
                if A*(q-1) - min(A, rho) > Dlt:
                    raise AssertionError(('delta bound', m, k, L0))
                n_delta += 1
                if q >= 3:
                    nT1 += 1
                    minD_q3 = min(minD_q3, D)
                    assert D >= 1, ('T1', m, k, L0, D)
                else:  # q == 2
                    assert D >= 0, ('q2', m, k, L0, D)
                    if L0 == m:
                        nT2m += 1
                        pred = u*(2*m-s-u) - 3*u - 2*m + s + 4
                        assert pred == D, ('T2 formula', m, k, pred, D)
                        if D == 0:
                            eqT2.append([m, list(k)])
                        assert (D == 0) == (s == 0 and u == 1), ('T2 eq', m, k, D, s, u)
    cert['T1_rows'] = nT1; cert['T1_minD'] = minD_q3
    cert['T2_L0m_rows'] = nT2m; cert['T2_equality_count'] = len(eqT2)
    cert['delta_bound_checks'] = n_delta
    cert['q1_minD'] = minD_q1
    assert nT1 > 300 and minD_q3 >= 1 and len(eqT2) > 0

    # ---------- T2 for all q=2 semigroups up to m=12 (all A subsets) ----------
    # q=2 means all k_r in {1,2}; every such vector is a valid Kunz vector.
    n_q2 = 0; eq_q2 = 0
    for m in range(3, 13):
        for mask in range(1 << (m-1)):
            k = [0] + [1 if (mask >> (r-1)) & 1 else 2 for r in range(1, m)]
            # q=2 iff at least one k_r = 2
            if all(k[r] == 1 for r in range(1, m)):
                continue
            s = 0
            w = [0] + [k[r]*m + r for r in range(1, m)]
            for r in range(1, m):
                dec = False
                for a in range(1, m):
                    for b in range(a, m):
                        if w[a] + w[b] == w[r]:
                            dec = True; break
                    if dec: break
                if dec: s += 1
            e = m - s
            u = sum(1 for r in range(1, m) if k[r] == 1)
            n_q2 += 1
            if u > s:                      # r = m-u < e
                D = u*(2*m - s - u) - 3*u - 2*m + s + 4
                assert D >= 0, ('T2 all', m, k, D)
                assert (D == 0) == (s == 0 and u == 1)
                if D == 0: eq_q2 += 1
    cert['T2_all_q2_semigroups'] = n_q2; cert['T2_all_q2_equalities'] = eq_q2

    # ---------- T2 general alpha: alpha >= rho and D = B0 + (e+r-2)(alpha-rho) ----------
    n_ga = 0; n_ga_eq = 0
    for m in range(3, 7):
        for k in enum_kunz(m, 4):
            st = stats(tuple(k))
            if st['q'] != 2:
                continue
            e = st['e']; s = st['s']; rho = st['rho']; c = st['c']; ell = st['ell']
            w = st['w']
            u = sum(1 for i in range(1, m) if k[i] == 1)
            if u <= s:
                continue
            r = m - u
            B0 = u*(2*m-s-u) - 3*u - 2*m + s + 4
            assert B0 >= 0 and (B0 == 0) == (s == 0 and u == 1)
            lo = max(1, c - m)
            for x in range(lo, c - m + 6*m):
                # x in S iff x >= w[x % m]
                if x < w[x % m]:
                    continue
                alpha = x + m - c
                assert alpha >= rho, ('alpha<rho', m, k, x)
                D = B0 + (e + r - 2)*(alpha - rho)
                # cross-check with the general eta=1 formula (1.1)
                D1 = (e + r)*ell - 2*c + (r - 3*e + 4) + (e + r - 2)*alpha
                assert D == D1, ('general alpha formula', m, k, x, D, D1)
                assert D >= B0 >= 0
                n_ga += 1
                if D == 0:
                    assert s == 0 and u == 1 and alpha == rho
                    n_ga_eq += 1
    # explicit counterexample-style witness: alpha > rho is admissible
    st = stats((0, 1, 2, 2, 1))
    idat = ideal_stats(st, (3, 0, 0, 0, 1))
    e = st['e']; s = st['s']; rho = st['rho']
    u = sum(1 for i in range(1, 5) if st['k'][i] == 1)
    B0 = u*(2*5-s-u) - 3*u - 10 + s + 4
    assert idat['eta'] == 1 and idat['r'] == 3 and idat['alpha'] == 2 and idat['delta'] == 4
    assert idat['slack'] - 4*(e-1) == 8
    assert B0 == 3 and 8 == B0 + (e + idat['r'] - 2)*(idat['alpha'] - rho)
    cert['T2_general_alpha_rows'] = n_ga
    cert['T2_general_alpha_equalities'] = n_ga_eq
    cert['T2_witness_m5_slack'] = idat['slack']
    cert['T2_witness_m5_B0'] = B0

    # ---------- R1: r=1 structure and Corollary on the ideal box ----------
    n_r1 = 0; minD_r1_s2 = 10**9; n_r1_em = 0
    for m in range(2, 6):
        for k in enum_kunz(m, 4):
            st = stats(tuple(k)); e = st['e']; ell = st['ell']; W = st['W']; s = st['s']
            for lam in enum_lambda(st, 4):
                idat = ideal_stats(st, lam)
                if idat is None or idat['r'] != 1:
                    continue
                n_r1 += 1
                b = min(idat['cvec'])          # E = b + S, b = least element of E
                assert idat['delta'] == b and idat['alpha'] == b
                assert idat['eta'] == ell
                assert idat['slack'] == 2*W + 2*ell + (e-1)*b
                D = idat['slack'] - 4*(e-1)
                assert D == 2*W + 2*ell + (e-1)*(b-4)
                if e < m: n_r1_em += 1
                if s <= 2:
                    assert D >= 0, ('cor r1 s<=2', m, k, lam, D)
                    minD_r1_s2 = min(minD_r1_s2, D)
    cert['R1_pairs'] = n_r1; cert['R1_minD_s_le_2'] = minD_r1_s2
    assert n_r1 > 50

    # ---------- RH: restricted-H reduction identities ----------
    n_rh = 0
    for m in range(3, 6):
        for k in enum_kunz(m, 4):
            st = stats(tuple(k)); e = st['e']; s = st['s']; q = st['q']; ell = st['ell']; c = st['c']
            u = sum(1 for i in range(1, m) if k[i] == 1)
            H1 = (e+1)*(ell+1) - 2*c
            if u > s and e < m:
                assert H1 >= 2, ('RH u>s', m, k, H1)
                if q >= 3: assert H1 >= 4
            for lam in enum_lambda(st, 3):
                idat = ideal_stats(st, lam)
                if idat is None or idat['r'] == 0:
                    continue
                assert idat['Hm'] == H1 + (e+1)*(idat['eta']-1)
                if u > s and idat['r'] < e and e < m:
                    assert idat['Hm'] >= 2 + (e+1)*(idat['eta']-1)
                n_rh += 1
    cert['RH_checks'] = n_rh

    # ---------- INEQ: algebraic inequality chain of Theorem 1 ----------
    # parameters: e>=3, s>=0, t>=0, A=s+1+t, A<=e-1, m=e+s, A<=m-2, q>=3, 0<=rho<=m-2
    n_ineq = 0; min_ineq = 10**9
    for e in range(3, 30):
        for s in range(0, 30):
            m = e + s
            for t in range(0, e-1):
                A = s + 1 + t
                if A > e-1 or A > m-2:
                    continue
                r = e - 1 - t
                for q in range(3, 15):
                    for rho in range(0, m-1):
                        Delta0 = A*(q-1) - min(A, rho)
                        assert Delta0 >= 1
                        F = (2*e-1-t)*Delta0 - (s+A)*q + 2*rho + (r-3*e+4)
                        # this is the lower bound for D (alpha term dropped, Delta=Delta0)
                        assert F >= 1, ('INEQ', e, s, t, q, rho, F)
                        n_ineq += 1
                        min_ineq = min(min_ineq, F)
    cert['INEQ_rows'] = n_ineq; cert['INEQ_min'] = min_ineq

    # ---------- CEN: raw ideal census in the box m<=5, q<=4, alpha<=3 ----------
    cnt = 0; minS4 = 10**9; minH = 10**9; viol = 0
    for m in range(4, 6):
        for k in enum_kunz(m, 4):
            st = stats(tuple(k)); e = st['e']
            for lam in enum_lambda(st, 3):
                idat = ideal_stats(st, lam)
                if idat is None or idat['r'] == 0:
                    continue
                cnt += 1
                if idat['r'] < e:
                    D = idat['slack'] - 4*(e-1)
                    minS4 = min(minS4, D)
                    if D < 0: viol += 1
                if e < m and idat['r'] < e:
                    minH = min(minH, idat['Hm'])
                    if idat['Hm'] < 2: viol += 1
    cert['CEN_ideals'] = cnt; cert['CEN_minS4'] = minS4; cert['CEN_minH_res'] = minH
    cert['CEN_violations'] = viol
    assert viol == 0

    with open('verify_certificate.json', 'w') as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    print(json.dumps(cert, indent=1, sort_keys=True))
    print('ALL CHECKS PASSED')

main()
