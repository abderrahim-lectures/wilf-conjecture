#!/usr/bin/env python3
"""Exact verifier for Easy-axiom V member m4 (swarm smxyoavkc).

Direction d6: unconditional C(S) = (m+e)*ell - 2*c >= 0 and node 3 for r=m.
All arithmetic is exact Python integer arithmetic; no floating point.
Checks:
  1. exact identities and deficit-localization Lemma 1.1 on all valid Kunz
     vectors with 3 <= m <= 8, 1 <= k_r <= 6 (66,487 rows);
  2. Lemma 1.1 and C(S)>=0 on structured deficit vectors for q <= 10, m <= 7
     with Delta < q (including q > 6 not covered by the C++ box);
  3. sharpness witnesses and T_{m,q} equality family;
  4. node-3 formula for r=m on E=[c,infinity) and intervals [b,infinity);
  5. cross-check of the deterministic C++ scan output scan_m4.out
     (23,126,149 rows, m <= 12, Q <= 6) and its SHA-256.
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

# ----------------------------------------------------------------------------
# Basic exact semigroup / Kunz utilities (no floating point)
# ----------------------------------------------------------------------------

def valid_kunz(k):
    m = len(k)
    if k[0] != 0 or any(k[r] < 1 for r in range(1, m)):
        return False
    for a in range(1, m):
        for b in range(a, m):
            s = a + b
            if s >= m:
                r = s - m
                eps = 1
            else:
                r = s
                eps = 0
            if r == 0:
                continue
            if k[r] > k[a] + k[b] + eps:
                return False
    return True


def stats(k):
    """Exact invariants of the numerical semigroup with Kunz vector k."""
    m = len(k)
    assert valid_kunz(k)
    q = max(k[1:])
    w = [0] * m
    for r in range(1, m):
        w[r] = k[r] * m + r
    maxw = max(w)
    c = maxw - m + 1
    rmax = max(r for r in range(1, m) if k[r] == q)
    rho_direct = q * m - c
    rho_rmax = m - 1 - rmax
    assert rho_direct == rho_rmax
    rho = rho_direct
    assert 0 <= rho <= m - 2
    assert q == (c + m - 1) // m
    # decomposable nonzero Apery residues (unordered pairs with repetition)
    dec = [False] * m
    for a in range(1, m):
        wa = w[a]
        for b in range(a, m):
            v = wa + w[b]
            r = v % m
            if r != 0 and v == w[r]:
                dec[r] = True
    s = sum(1 for r in range(1, m) if dec[r])
    e = m - s
    # ell = |S cap [0,c)|
    ell = 0
    for r in range(m):
        wr = w[r]
        if wr < c:
            ell += (c - 1 - wr) // m + 1
    g = sum(k[1:])
    assert ell == c - g
    Delta = ell - q
    # d_r = b_r - k_r, Delta = sum d_r
    d = [0] * m
    Dsum = 0
    Dq = 0
    for r in range(1, m):
        b = q if r <= rmax else q - 1
        d[r] = b - k[r]
        assert d[r] >= 0
        Dsum += d[r]
        Dq += q - k[r]
    assert Dsum == Delta
    assert Dq == Delta + rho
    W = e * ell - c
    C = (m + e) * ell - 2 * c
    assert C == (m + e) * Delta + 2 * rho - s * q
    assert W == e * Delta - s * q + rho
    s_B = e * Dq - s * q
    assert s_B == W + (e - 1) * rho
    return dict(m=m, k=tuple(k), q=q, rmax=rmax, rho=rho, w=w, c=c,
                dec=dec, s=s, e=e, ell=ell, g=g, Delta=Delta, d=d,
                Dq=Dq, W=W, C=C, s_B=s_B)


def ideal_stats(st, lam):
    """Exact invariants of the S-ideal with Apery boundary vector lam."""
    m = st['m']
    w = st['w']
    c = st['c']
    ell = st['ell']
    e = st['e']
    W = st['W']
    assert len(lam) == m
    assert lam[0] >= 1 and all(x >= 0 for x in lam)
    cvec = [w[i] + lam[i] * m for i in range(m)]
    # ideal closure E + S subset E
    for i in range(m):
        ci = cvec[i]
        for j in range(1, m):
            if ci + w[j] < cvec[(i + j) % m]:
                return None
    delta = sum(lam)
    Cmax = max(cvec)
    maxw = max(w)
    alpha = max(0, Cmax - maxw)
    eta = ell + alpha - delta
    assert eta >= 0
    r = 0
    for i in range(m):
        minimal = True
        for a in range(1, m):
            diff = cvec[i] - w[a]
            if diff >= 0 and diff >= cvec[(i - a) % m]:
                minimal = False
                break
        if minimal:
            r += 1
    slack = 2 * r * ell + 2 * (e + r - 1) * alpha + 2 * W - (e + r) * delta
    slack2 = (e + r) * (ell + eta) - 2 * c + (e + r - 2) * alpha
    assert slack == slack2
    return dict(r=r, delta=delta, alpha=alpha, eta=eta, slack=slack,
                cvec=cvec, lam=tuple(lam))


def ideal_from_gens(st, gens):
    """Boundary vector lambda of E = union_{b in gens} (b + S)."""
    m = st['m']
    w = st['w']
    INF = 10 ** 30
    cvec = [INF] * m
    for b in gens:
        rb = b % m
        for j in range(m):
            r = (rb + j) % m
            val = b + w[j]
            if val < cvec[r]:
                cvec[r] = val
    assert all(x < INF for x in cvec)
    lam = []
    for i in range(m):
        assert cvec[i] >= w[i]
        assert (cvec[i] - w[i]) % m == 0
        lam.append((cvec[i] - w[i]) // m)
    return tuple(lam)


def enumerate_kunz(m, Q):
    """All valid Kunz vectors of length m with 1 <= k_r <= Q."""
    k = [0] * m

    def partial_ok(r):
        for i in range(1, r):
            j = r - i
            if j >= i and j < r and k[i] + k[j] < k[r]:
                return False
        for i in range(1, r):
            j = r + m - i
            if i <= j and j < r and k[i] + k[j] + 1 < k[r]:
                return False
        for j in range(1, r + 1):
            ss = r + j - m
            if 1 <= ss <= r and k[r] + k[j] + 1 < k[ss]:
                return False
        return True

    def dfs(pos):
        if pos == m:
            yield tuple(k)
            return
        for val in range(1, Q + 1):
            k[pos] = val
            if partial_ok(pos):
                yield from dfs(pos + 1)
        k[pos] = 0

    yield from dfs(1)


def lemma_check(st):
    """Return (ok, which) for Lemma 1.1 conditions."""
    q, Delta, s = st['q'], st['Delta'], st['s']
    if Delta <= q - 2 and s > 1:
        return False, 'a'
    if Delta == q - 1 and s > 3:
        return False, 'b'
    if Delta < q and s >= 2 and not (Delta == q - 1 and s <= 3):
        return False, 'c'
    return True, ''


# ----------------------------------------------------------------------------
# 1. Exhaustive Python Kunz box: 3 <= m <= 8, 1 <= k_r <= 6
# ----------------------------------------------------------------------------
def check_small_box():
    rows = 0
    delta_lt_q_s2 = 0
    Czero = 0
    Czero_T = 0
    qmax = 0
    for m in range(3, 9):
        for ktuple in enumerate_kunz(m, 6):
            st = stats(ktuple)
            rows += 1
            ok, which = lemma_check(st)
            assert ok, (which, st)
            assert st['C'] >= 0, st
            if st['Delta'] < st['q'] and st['s'] >= 2:
                delta_lt_q_s2 += 1
                assert st['Delta'] == st['q'] - 1 and st['s'] <= 3, st
            if st['C'] == 0:
                Czero += 1
                assert all(ktuple[r] == st['q'] for r in range(1, m)), st
                Czero_T += 1
            qmax = max(qmax, st['q'])
    expected_rows = 66487  # m=3..8, Q=6; matches scan_m4.out cum_rows
    assert rows == expected_rows, (rows, expected_rows)
    return dict(rows=rows, delta_lt_q_s2=delta_lt_q_s2,
                Czero=Czero, Czero_T=Czero_T, qmax=qmax)


# ----------------------------------------------------------------------------
# 2. Structured deficit enumeration for q <= 10, m <= 7, Delta < q
# ----------------------------------------------------------------------------
def deficit_vectors(m, q, Delta):
    """All valid Kunz vectors with max k = q, given rmax, Delta<q.

    Every valid vector with max k = q and fixed actual rmax has d_rmax=0
    and sum d_r = Delta; this enumerates them exactly once.
    """
    for rmax in range(1, m):
        b = [0] * m
        for r in range(1, m):
            b[r] = q if r <= rmax else q - 1
        slots = [r for r in range(1, m) if r != rmax]
        caps = {r: b[r] - 1 for r in slots}
        cur = {r: 0 for r in slots}
        k = b[:]

        def rec(pos, rem):
            if rem == 0:
                kk = [0] + [b[r] - cur.get(r, 0) for r in range(1, m)]
                if kk[rmax] != q:
                    return
                if max(kk[1:]) != q:
                    return
                if max(r for r in range(1, m) if kk[r] == q) != rmax:
                    return
                if valid_kunz(kk):
                    yield tuple(kk)
                return
            if pos == len(slots):
                return
            r = slots[pos]
            maxv = min(caps[r], rem)
            for v in range(maxv + 1):
                cur[r] = v
                yield from rec(pos + 1, rem - v)
            cur[r] = 0

        yield from rec(0, Delta)


def check_structured_deficit():
    rows = 0
    delta_lt_q_s2 = 0
    q_hi = 10
    for m in range(3, 8):
        for q in range(1, q_hi + 1):
            for Delta in range(0, q):  # only Delta < q
                for ktuple in deficit_vectors(m, q, Delta):
                    st = stats(ktuple)
                    assert st['q'] == q and st['Delta'] == Delta
                    rows += 1
                    ok, which = lemma_check(st)
                    assert ok, (which, st)
                    assert st['C'] >= 0, st
                    if st['s'] >= 2:
                        delta_lt_q_s2 += 1
                        assert Delta == q - 1 and st['s'] <= 3, st
    return dict(rows=rows, delta_lt_q_s2=delta_lt_q_s2, q_hi=q_hi, m_hi=7)


# ----------------------------------------------------------------------------
# 3. Sharpness witnesses and equality family
# ----------------------------------------------------------------------------
def check_witnesses():
    # (a) Lemma 1.1(a) sharp: Delta = q-2, s = 1 (a loop)
    k_a = (0, 3, 3, 1)  # m=4
    st_a = stats(k_a)
    assert (st_a['q'], st_a['Delta'], st_a['s']) == (3, 1, 1)
    assert st_a['C'] > 0
    # (b) Lemma 1.1(b) sharp: Delta = q-1, s = 2
    k_b = (0, 3, 1, 1, 2)  # m=5
    st_b = stats(k_b)
    assert (st_b['q'], st_b['Delta'], st_b['s']) == (3, 2, 2)
    assert st_b['e'] == 3 and st_b['rho'] == 3 and st_b['C'] == 16
    # (c) Lemma 1.1(b) sharp: Delta = q-1, s = 3
    k_c = (0, 3, 1, 1, 2, 2, 2)  # m=7
    st_c = stats(k_c)
    assert (st_c['q'], st_c['Delta'], st_c['s']) == (3, 2, 3)
    assert st_c['e'] == 4 and st_c['rho'] == 5 and st_c['C'] == 23
    # (d) larger q witness: q=6, Delta=5=q-1, s=2
    k_d = (0, 6, 3, 5, 2)  # m=5
    st_d = stats(k_d)
    assert (st_d['q'], st_d['Delta'], st_d['s']) == (6, 5, 2)
    assert st_d['e'] == 3 and st_d['rho'] == 3 and st_d['C'] == 34
    # (e) equality family T_{m,q}: k_r = q for all r, 2 <= m <= 12, 1 <= q <= 6
    eq_rows = 0
    for m in range(2, 13):
        for q in range(1, 7):
            kt = tuple([0] + [q] * (m - 1))
            st = stats(kt)
            assert st['q'] == q and st['rho'] == 0 and st['Delta'] == 0
            assert st['s'] == 0 and st['e'] == m and st['ell'] == q
            assert st['c'] == q * m and st['C'] == 0
            # node-3 formula on E=[c,infinity)
            c0 = st['c']
            lam = ideal_from_gens(st, list(range(c0, c0 + m)))
            idst = ideal_stats(st, lam)
            assert idst is not None and idst['r'] == m
            assert idst['eta'] == 0 and idst['alpha'] == 0
            assert idst['slack'] == 0
            eq_rows += 1
    return dict(witnesses={
        'delta_qminus2_s1': {'k': list(k_a), 'm': 4, 'q': st_a['q'],
                             'rho': st_a['rho'], 'Delta': st_a['Delta'],
                             's': st_a['s'], 'C': st_a['C']},
        'delta_qminus1_s2': {'k': list(k_b), 'm': 5, 'q': st_b['q'],
                             'rho': st_b['rho'], 'Delta': st_b['Delta'],
                             's': st_b['s'], 'C': st_b['C']},
        'delta_qminus1_s3': {'k': list(k_c), 'm': 7, 'q': st_c['q'],
                             'rho': st_c['rho'], 'Delta': st_c['Delta'],
                             's': st_c['s'], 'C': st_c['C']},
        'q6_delta_qminus1_s2': {'k': list(k_d), 'm': 5, 'q': st_d['q'],
                                'rho': st_d['rho'], 'Delta': st_d['Delta'],
                                's': st_d['s'], 'C': st_d['C']},
    }, eq_rows=eq_rows)


# ----------------------------------------------------------------------------
# 4. Node-3 r=m formula on constructed r=m ideals
# ----------------------------------------------------------------------------
def check_r_m_ideals():
    tested = 0
    r_m_count = 0
    for m in range(3, 8):
        for Q in (2, 3):
            for ktuple in enumerate_kunz(m, Q):
                st = stats(ktuple)
                # E=[c,infty)
                ideals = [st['c'], st['c'] + 1, st['c'] + 2]
                for b in ideals:
                    lam = ideal_from_gens(st, list(range(b, b + m)))
                    idst = ideal_stats(st, lam)
                    tested += 1
                    assert idst is not None
                    if idst['r'] == m:
                        r_m_count += 1
                        expected = (st['C'] + (m + st['e']) * idst['eta']
                                    + (m + st['e'] - 2) * idst['alpha'])
                        assert idst['slack'] == expected, (st, idst, expected)
                        assert idst['slack'] >= 0
    return dict(ideals_tested=tested, r_eq_m_tested=r_m_count)


# ----------------------------------------------------------------------------
# 5. Cross-check deterministic C++ scan output and hash
# ----------------------------------------------------------------------------
def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(65536), b''):
            h.update(chunk)
    return h.hexdigest()


def check_cpp_output():
    out_path = os.path.join(HERE, 'scan_m4.out')
    src_path = os.path.join(HERE, 'scan_m4.cpp')
    h_out = sha256_file(out_path)
    h_src = sha256_file(src_path)
    text = open(out_path, 'r', encoding='utf-8').read()
    lines = text.strip().splitlines()
    assert lines and lines[0] == 'SCAN mlo=3 mhi=12 QMAX=6'
    assert 'SCAN_M4_OK' in lines
    total_line = [l for l in lines if l.startswith('TOTAL ')]
    assert len(total_line) == 1
    tl = total_line[0]
    expected_substrings = [
        'rows=23126149',
        'ident_fail=0',
        'lemma_checked=105276',
        'lemma_fail=0',
        'lemma_a_checked=38420',
        'lemma_a_fail=0',
        'lemma_b_checked=66856',
        'lemma_b_fail=0',
        'delta_lt_q_s2=760',
        'delta_lt_q_s2_with_Delta_qminus1=760',
        'Cneg=0',
        'Czero=60',
        'Czero_T=60',
        'Czero_nontriv=0',
    ]
    for sub in expected_substrings:
        assert sub in tl, (sub, tl)
    # per-m cumulative rows from C++ scan (m=3..12)
    cum = [26, 162, 693, 3489, 14010, 66487, 274199, 1242546,
           5008797, 23126149]
    for idx, m in enumerate(range(3, 13)):
        prefix = f'M={m} box_rows='
        ml = [l for l in lines if l.startswith(prefix)]
        assert len(ml) == 1
        assert f'cum_rows={cum[idx]}' in ml[0], ml[0]
    return dict(cpp_rows=23126149, cpp_sha256=h_out, cpp_src_sha256=h_src,
                cpp_cum_rows=cum)


def main():
    small = check_small_box()
    structured = check_structured_deficit()
    wit = check_witnesses()
    rm = check_r_m_ideals()
    cpp = check_cpp_output()
    cert = {
        'member': 'm4',
        'swarm': 'smxyoavkc',
        'direction': 'd6',
        'main_results': [
            'Lemma 1.1 deficit localization: Delta<=q-2 => s<=1; Delta=q-1 => s<=3; hence s>=2,Delta<q => Delta=q-1,s<=3',
            'Theorem 1.4: C(S)=(m+e)*ell-2*c >= 0 for every proper numerical semigroup, equality iff S=T_{m,q}',
            'Corollary 1.5: node 3 holds for all proper S-ideals with r=m, equality iff S=T_{m,q} and E=[c,infinity)',
            'Corollary 1.6: the residual open region for C(S) in Easy-axiom IV is empty'
        ],
        'small_python_box': small,
        'structured_deficit_scan': structured,
        'witnesses': wit['witnesses'],
        'equality_family_rows': wit['eq_rows'],
        'r_m_ideal_checks': rm,
        'cpp_scan': cpp,
        'reproduction_command': 'bash research/easy-axiom-5/m4/run_all.sh',
    }
    cert_path = os.path.join(HERE, 'm4_certificate.json')
    with open(cert_path, 'w', encoding='utf-8') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
        f.write('\n')
    print('small_python_box:', small)
    print('structured_deficit_scan:', structured)
    print('witnesses:', wit['witnesses'])
    print('equality_family_rows:', wit['eq_rows'])
    print('r_m_ideal_checks:', rm)
    print('cpp_scan:', cpp)
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
