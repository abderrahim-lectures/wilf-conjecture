#!/usr/bin/env python3
"""Exact verifier for the eta=1, delta=2 C3 classification (swarm smxyih9bx, m2).

All arithmetic is exact Python integer arithmetic; no floats are used anywhere.
Run from the repository root:
    python3 research/shallow-target-3/m2/verify.py
It writes certificate.json next to this file and exits 0 iff all checks pass.
"""
import itertools
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# Basic semigroup / ideal routines in exact integers
# ---------------------------------------------------------------------------
def valid_kunz(m, w):
    """w[0]=0, w[r]=r+m*k_r.  Check all Apéry sum inequalities."""
    for i in range(1, m):
        for j in range(1, m):
            if w[i] + w[j] < w[(i + j) % m]:
                return False
    return True


def semigroup_stats(w):
    """Exact invariants of S from its Apéry set w modulo m=|w|."""
    m = len(w)
    M = max(w)
    c = M - m + 1                       # conductor (S != N)
    ell = sum((M - w[i]) // m for i in range(m))  # |S cap [0,c)|
    prim = []
    for i in range(1, m):
        wi = w[i]
        dec = False
        for a in range(1, m):
            rem = wi - w[a]
            if rem > 0:
                b = rem % m
                if b != 0 and w[b] == rem:
                    dec = True
                    break
        if not dec:
            prim.append(i)
    e = 1 + len(prim)                   # m plus primitive nonzero Apéry elements
    W = e * ell - c
    g = c - ell
    return dict(m=m, w=w, M=M, c=c, ell=ell, prim=prim, e=e, W=W, g=g)


def ideal_stats(w, lam, st=None):
    """Boundary vector e_i = w_i + lam_i*m of a proper S-ideal E.

    Returns None if the ideal closure inequalities fail.  Otherwise returns
    r (minimal ideal generators), delta, alpha, eta, slack and boundary data.
    """
    m = len(w)
    if lam[0] < 1 or any(x < 0 for x in lam):
        return None
    cv = [w[i] + lam[i] * m for i in range(m)]
    for i in range(m):
        for j in range(1, m):
            if cv[i] + w[j] < cv[(i + j) % m]:
                return None
    if st is None:
        st = semigroup_stats(w)
    M = st['M']
    e = st['e']
    ell = st['ell']
    W = st['W']
    prim = st['prim']
    delta = sum(lam)
    alpha = max(0, max(cv) - M)
    r = 0
    B = []
    for i in range(m):
        minimal = True
        for j in prim:
            if cv[i] - w[j] >= cv[(i - j) % m]:
                minimal = False
                break
        if minimal:
            r += 1
            B.append(cv[i])
    eta = ell + alpha - delta
    cT = st['c'] + alpha
    slack = 2 * r * ell + 2 * (e + r - 1) * alpha + 2 * W - (e + r) * delta
    return dict(r=r, delta=delta, alpha=alpha, eta=eta, slack=slack,
                cv=cv, B=sorted(B), e=e, ell=ell, W=W, M=M, c=st['c'],
                g=st['g'], m=m, lam=tuple(lam), cT=cT, st=st)


def in_S(w, x):
    return x >= w[x % len(w)]


def in_E(cv, x):
    return x >= cv[x % len(cv)]


def t_type(w):
    """Type t(S): number of pseudo-Frobenius numbers."""
    m = len(w)
    cnt = 0
    for i in range(1, m):
        if all(w[i] - m + w[j] >= w[(i + j) % m] for j in range(1, m)):
            cnt += 1
    return cnt


# ---------------------------------------------------------------------------
# 1. Exhaustive Kunz/ideal box 2<=m<=6, 1<=k_r<=4, ideal gap <=4
# ---------------------------------------------------------------------------
def box_checks():
    out = dict(semigroups=0, ideals=0, r_lt_e=0, eta_ge_1_checked=0,
               eta_fail=0, delta_lemma_fail=0, slack_id_fail=0,
               neg_slack_all=0, neg_slack_rlt_e=0, G_viol_all=0, G_viol_rlt_e=0,
               eta_brute_fail=0, four_e_viol_rlt_e=0,
               slice_count=0, slice_bad=0, slice_rows=[],
               slice_equal_rows=[],
               H_viol_e_lt_m_r_lt_e=0)
    for m in range(2, 7):
        for ks in itertools.product(range(1, 5), repeat=m - 1):
            w = [0] + [i + m * ks[i - 1] for i in range(1, m)]
            if not valid_kunz(m, w):
                continue
            st = semigroup_stats(w)
            out['semigroups'] += 1
            M = st['M']
            uppers = [(M + 4 - w[i]) // m for i in range(m)]
            uppers[0] = max(uppers[0], 1)
            if min(uppers) < 0:
                continue
            ranges = [range(1 if i == 0 else 0, uppers[i] + 1) for i in range(m)]
            for lam in itertools.product(*ranges):
                rs = ideal_stats(w, lam, st)
                if rs is None:
                    continue
                out['ideals'] += 1
                e = st['e']; r = rs['r']; ell = st['ell']; alpha = rs['alpha']
                eta = rs['eta']; delta = rs['delta']; g = st['g']
                cT = rs['cT']
                # Exact identity slack = (e+r)(ell+alpha+eta)-2cT
                if rs['slack'] != (e + r) * (ell + alpha + eta) - 2 * cT:
                    out['slack_id_fail'] += 1
                # Brute-force eta = |E cap [0,cT)|
                ecnt = sum(1 for x in range(cT) if in_E(rs['cv'], x))
                if ecnt != eta:
                    out['eta_brute_fail'] += 1
                if rs['slack'] < 0:
                    out['neg_slack_all'] += 1
                G_all = (e + r) * (ell + eta) - 2 * st['c']
                if G_all < 0:
                    out['G_viol_all'] += 1
                # Lemma delta >= e-r+1 (all proper ideals, not just r<e)
                if delta < e - r + 1:
                    out['delta_lemma_fail'] += 1
                if r < e:
                    out['r_lt_e'] += 1
                    out['eta_ge_1_checked'] += 1
                    if eta < 1:
                        out['eta_fail'] += 1
                    if rs['slack'] < 0:
                        out['neg_slack_rlt_e'] += 1
                    G = (e + r) * (ell + eta) - 2 * st['c']
                    if G < 0:
                        out['G_viol_rlt_e'] += 1
                    if rs['slack'] < 4 * (e - 1):
                        out['four_e_viol_rlt_e'] += 1
                    if e < st['m']:
                        H = (e + 1) * (ell + eta) - 2 * st['c']
                        if H < 0:
                            out['H_viol_e_lt_m_r_lt_e'] += 1
                    # Slice eta=1, delta=2
                    if eta == 1 and delta == 2:
                        out['slice_count'] += 1
                        # r=e-1 must hold when r<e and delta=2
                        ok = (r == e - 1)
                        # S below cT must be {0,m,p}, then reals:
                        Sbelow = [x for x in range(cT) if in_S(w, x)]
                        ok = ok and len(Sbelow) == 3 and Sbelow[0] == 0 and Sbelow[1] == m
                        p = Sbelow[2] if len(Sbelow) == 3 else None
                        ok = ok and p is not None and e == m
                        if p is not None:
                            ok = ok and (p > m and m + 2 <= cT <= 2 * m
                                         and 2 * p >= cT + m and p < cT)
                        # E must be {m} union [cT,infinity)
                        for x in range(0, cT + m):
                            if in_E(rs['cv'], x) != (x == m or x >= cT):
                                ok = False
                                break
                        # exact formula for slack
                        ok = ok and (rs['slack'] == 8 * m - 4 - 2 * cT)
                        ok = ok and (g == cT - 3)
                        if not ok:
                            out['slice_bad'] += 1
                        row = dict(m=m, w=w, lam=list(lam), e=e, r=r, delta=delta,
                                   alpha=alpha, eta=eta, cT=cT, p=p,
                                   ell=ell, g=g, slack=rs['slack'])
                        if len(out['slice_rows']) < 50:
                            out['slice_rows'].append(row)
                        if rs['slack'] == 4 * (e - 1):
                            out['slice_equal_rows'].append(row)
    return out


# ---------------------------------------------------------------------------
# 2. The infinite classified family: exact checks for all small parameters
# ---------------------------------------------------------------------------
def family_checks():
    """Check every (m,cT,p) in m<=30 and a deterministic larger sample."""
    rows = 0
    failures = 0
    equality_rows = 0
    alpha_hist = {0: 0, 1: 0, 2: 0}
    min_G = None
    param_list = []
    for m in range(2, 31):
        for cT in range(m + 2, 2 * m + 1):
            pmin = (cT + m + 1) // 2  # ceil((cT+m)/2)
            for p in range(pmin, cT):
                param_list.append((m, cT, p))
    # deterministic sample beyond m=30
    for m in range(31, 101):
        for cT in (m + 2, (3 * m) // 2, 2 * m - 1, 2 * m):
            if cT > 2 * m or cT < m + 2:
                continue
            pmin = (cT + m + 1) // 2
            for p in (pmin, cT - 1):
                if pmin <= p < cT:
                    param_list.append((m, cT, p))
    for (m, cT, p) in param_list:
        # S = {0,m,p} union [cT,infty); compute its Apéry set mod m directly.
        w = [None] * m
        for x in range(0, cT + m):
            if x == 0 or x == m or x == p or x >= cT:
                r = x % m
                if w[r] is None:
                    w[r] = x
        assert all(x is not None for x in w)
        if not valid_kunz(m, w):
            failures += 1
            continue
        st = semigroup_stats(w)
        # Boundary vector of E = {m} union [cT,infty)
        cv = [None] * m
        for x in range(0, cT + m):
            if x == m or x >= cT:
                r = x % m
                if cv[r] is None:
                    cv[r] = x
        lam = [(cv[i] - w[i]) // m for i in range(m)]
        rs = ideal_stats(w, lam, st)
        rows += 1
        if rs is None:
            failures += 1
            continue
        e = st['e']; r = rs['r']
        ok = (e == m and r == m - 1 and rs['delta'] == 2 and rs['eta'] == 1
              and rs['cT'] == cT and st['g'] == cT - 3
              and st['ell'] + rs['alpha'] == 3
              and rs['slack'] == 8 * m - 4 - 2 * cT
              and rs['slack'] >= 4 * (e - 1))
        # alpha classification
        if cT == m + 2 and p == m + 1:
            alpha_pred = 2
        elif p == cT - 1:
            alpha_pred = 1
        else:
            alpha_pred = 0
        ok = ok and rs['alpha'] == alpha_pred
        if rs['alpha'] not in alpha_hist:
            ok = False
        else:
            alpha_hist[rs['alpha']] += 1
        # G-margin strictly positive
        G = (e + r) * (st['ell'] + rs['eta']) - 2 * st['c']
        if G <= 0:
            ok = False
        if min_G is None or G < min_G:
            min_G = G
        # equality in slack >= 4(e-1)
        if rs['slack'] == 4 * (e - 1):
            equality_rows += 1
            if cT != 2 * m:
                ok = False
        if cT == 2 * m and rs['slack'] != 4 * (e - 1):
            ok = False
        if not ok:
            failures += 1
    return dict(rows=rows, failures=failures, equality_rows=equality_rows,
                alpha_hist=alpha_hist, min_G_margin=min_G)


# ---------------------------------------------------------------------------
# 3. Direct check of the equality family in the classical generators form
# ---------------------------------------------------------------------------
def equality_family_direct():
    rows = 0
    failures = 0
    for m in range(2, 61):
        for p in range((3 * m + 1) // 2, 2 * m):  # ceil(3m/2) <= p < 2m
            # S = <m,p> union [2m,infty)
            w = [None] * m
            for x in range(0, 3 * m):
                if x == 0 or x == m or x == p or x >= 2 * m:
                    r = x % m
                    if w[r] is None:
                        w[r] = x
            if any(x is None for x in w):
                failures += 1
                continue
            st = semigroup_stats(w)
            # E = {m} union [2m,infty)
            cv = [None] * m
            for x in range(0, 3 * m):
                if x == m or x >= 2 * m:
                    r = x % m
                    if cv[r] is None:
                        cv[r] = x
            lam = [(cv[i] - w[i]) // m for i in range(m)]
            rs = ideal_stats(w, lam, st)
            rows += 1
            if rs is None:
                failures += 1
                continue
            ok = (st['e'] == m and rs['r'] == m - 1 and rs['delta'] == 2
                  and rs['eta'] == 1 and rs['cT'] == 2 * m
                  and rs['slack'] == 4 * (m - 1)
                  and st['g'] == 2 * m - 3)
            if not ok:
                failures += 1
    return dict(rows=rows, failures=failures)


# ---------------------------------------------------------------------------
# 4. Exact algebraic identity checks on a deterministic semi-random set of
#    valid Kunz vectors and ideals (using a fixed LCG, pure integers)
# ---------------------------------------------------------------------------
def lcg(seed):
    s = seed & ((1 << 64) - 1)
    while True:
        s = (s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        yield s


def algebra_checks():
    gen = lcg(20261223)
    checked_sg = 0
    checked_ideals = 0
    failures = 0
    for _ in range(300):
        m = 3 + next(gen) % 15
        ks = [1 + next(gen) % 5 for _ in range(m - 1)]
        w = [0] + [i + m * ks[i - 1] for i in range(1, m)]
        if not valid_kunz(m, w):
            continue
        st = semigroup_stats(w)
        checked_sg += 1
        # random ideal boundary: lambda0>=1, others 0..4
        lam = [1 + next(gen) % 4] + [next(gen) % 5 for _ in range(m - 1)]
        rs = ideal_stats(w, lam, st)
        if rs is None:
            continue
        checked_ideals += 1
        e = st['e']; r = rs['r']; ell = st['ell']; alpha = rs['alpha']
        eta = rs['eta']; delta = rs['delta']; W = st['W']; cT = rs['cT']
        g = st['g']; c = st['c']; m0 = st['m']
        # identities from report
        lhs = rs['slack']
        if lhs != (e + r) * (ell + alpha + eta) - 2 * cT:
            failures += 1
        if lhs != 2 * W + 2 * r * eta + 2 * (e - 1) * alpha - (e - r) * delta:
            failures += 1
        # sharp identity: slack = F(e,r) + 2[(e+r-1)eta-g-1] + (e+r-2)s
        F = e * e - e - r * r + 3 * r
        s = delta - (e - r + 1)
        if lhs != F + 2 * ((e + r - 1) * eta - g - 1) + (e + r - 2) * s:
            failures += 1
        if delta < e - r + 1:
            failures += 1
        # eta = |E cap [0,cT)|
        count = 0
        for x in range(cT):
            if in_E(rs['cv'], x):
                count += 1
        if count != eta:
            failures += 1
    return dict(semigroups=checked_sg, ideals=checked_ideals, failures=failures)


def main():
    box = box_checks()
    fam = family_checks()
    eqfam = equality_family_direct()
    alg = algebra_checks()
    ok = (box['eta_fail'] == 0 and box['delta_lemma_fail'] == 0
          and box['slack_id_fail'] == 0 and box['eta_brute_fail'] == 0
          and box['neg_slack_all'] == 0 and box['G_viol_all'] == 0
          and box['neg_slack_rlt_e'] == 0
          and box['G_viol_rlt_e'] == 0 and box['four_e_viol_rlt_e'] == 0
          and box['H_viol_e_lt_m_r_lt_e'] == 0
          and box['slice_bad'] == 0 and box['slice_count'] > 0
          and fam['failures'] == 0 and fam['rows'] > 0
          and eqfam['failures'] == 0 and eqfam['rows'] > 0
          and alg['failures'] == 0)
    cert = dict(
        package='research/shallow-target-3/m2',
        all_checks_pass=ok,
        box=box,
        classified_family=fam,
        equality_family_direct=eqfam,
        algebra_random=alg,
    )
    with open(os.path.join(HERE, 'certificate.json'), 'w') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print('BOX semigroups', box['semigroups'], 'ideals', box['ideals'],
          'r<e', box['r_lt_e'], 'slice', box['slice_count'],
          'slice_bad', box['slice_bad'])
    print('BOX failures eta/delta/id/eta_brute/slack_all/G_all/slack_rlt/G_rlt/4e/H:',
          box['eta_fail'], box['delta_lemma_fail'], box['slack_id_fail'],
          box['eta_brute_fail'], box['neg_slack_all'], box['G_viol_all'],
          box['neg_slack_rlt_e'], box['G_viol_rlt_e'],
          box['four_e_viol_rlt_e'], box['H_viol_e_lt_m_r_lt_e'])
    print('FAMILY rows', fam['rows'], 'failures', fam['failures'],
          'equality_rows', fam['equality_rows'], 'alpha_hist', fam['alpha_hist'],
          'min_G', fam['min_G_margin'])
    print('EQ_FAMILY rows', eqfam['rows'], 'failures', eqfam['failures'])
    print('ALGEBRA random semigroups', alg['semigroups'], 'ideals',
          alg['ideals'], 'failures', alg['failures'])
    if not ok:
        raise SystemExit('CHECKS FAILED')
    print('ALL M2 SHALLOW-TARGET-3 CHECKS PASSED')


if __name__ == '__main__':
    main()
