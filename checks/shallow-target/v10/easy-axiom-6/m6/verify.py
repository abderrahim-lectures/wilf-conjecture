#!/usr/bin/env python3
"""Exact-arithmetic verifier for member m6 (swarm smy2o6bc9, direction d7).

All assertions use Python integers only; no floating point is used.
The main result is the counterexample S5 (m=10, q=2) to the open conjectures
C1/C2 of research/easy-axiom-5/m8/REPORT.md (results/easy-axiom-5.md sec. 5.6):
there is an S5-ideal with q=2, e=5<10, r=4<5, eta=2 and H_margin=2.
"""
import json, itertools
from pathlib import Path

# ---------- exact Kunz / ideal utilities (self-contained) ----------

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

def semsg_stats(k):
    k = list(k)
    assert valid_kunz(k)
    m = len(k)
    w = [0] + [k[r] * m + r for r in range(1, m)]
    M = max(w)
    c = M - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    dec = [False] * m
    for a in range(1, m):
        for b in range(1, m):
            s = w[a] + w[b]
            r = s % m
            if r != 0 and w[r] == s:
                dec[r] = True
    e = m - sum(1 for r in range(1, m) if dec[r])
    sdec = m - e
    g = sum(k[1:])
    ell = c - g
    P = sorted([m] + [w[r] for r in range(1, m) if not dec[r]])
    W = e * ell - c
    assert q == max(k[1:]) or m == 1
    return dict(m=m, k=tuple(k), w=w, M=M, F=M - m, c=c, q=q, rho=rho,
                dec=dec, R=[r for r in range(1, m) if dec[r]],
                e=e, s=sdec, g=g, ell=ell, P=P, W=W)

def ideal_info_maybe(st, lam):
    m = st['m']; w = st['w']; e = st['e']; ell = st['ell']
    cS = st['c']; g = st['g']; M = st['M']
    lam = tuple(lam)
    if lam[0] < 1 or any(x < 0 for x in lam):
        return None
    cvec = [w[i] + lam[i] * m for i in range(m)]
    for i in range(m):
        for j in range(1, m):
            if cvec[i] + w[j] < cvec[(i + j) % m]:
                return None
    delta = sum(lam)
    Cmax = max(cvec)
    assert Cmax >= M
    alpha = Cmax - M
    r = 0
    minimal_vals = []
    for i in range(m):
        good = True
        for j in range(1, m):
            if not (cvec[i] - w[j] < cvec[(i - j) % m]):
                good = False
                break
        if good:
            r += 1
            minimal_vals.append(cvec[i])
    eta = ell + alpha - delta
    H = (e + 1) * (ell + eta) - 2 * cS
    G = (e + r) * (ell + eta) - 2 * cS
    slack = (e + r) * (ell + eta) - 2 * cS + (e + r - 2) * alpha
    # identity checks from Easy-axiom IV/V
    assert H == (e - 1) * ell + (e + 1) * eta - 2 * g
    assert slack == 2 * st['W'] + 2 * r * eta + 2 * (e - 1) * alpha - (e - r) * delta
    assert slack == H + (r - 1) * (ell + eta) + (e + r - 2) * alpha
    return dict(lam=lam, cvec=cvec, delta=delta, alpha=alpha, eta=eta,
                r=r, H=H, G=G, slack=slack, minimal_vals=sorted(minimal_vals))

def ideal_info(st, lam):
    info = ideal_info_maybe(st, lam)
    assert info is not None, "ideal closure failed"
    return info

def qvector_from_ideal(st, info):
    """m6 Easy-axiom V q-vector theorem (general S-ideal form)."""
    m = st['m']; cvec = info['cvec']
    Cmax = max(cvec); istar = Cmax % m
    qv = []
    for p in range(m):
        i = (istar - p) % m
        assert (Cmax - cvec[i] - p) % m == 0
        qv.append((Cmax - cvec[i] - p) // m)
    assert qv[0] == 0 and all(x >= 0 for x in qv)
    assert sum(qv) == info['eta']
    # closure (2.7)
    k = st['k']
    for a in range(m):
        for b in range(m):
            assert qv[b] >= qv[a] - k[(a - b) % m] - (1 if a < b else 0)
    # red = m-r (2.8)
    red = 0
    for x in range(m):
        if any(qv[y] - qv[x] == k[(y - x) % m] + (1 if y < x else 0)
               for y in range(m) if y != x):
            red += 1
    assert red == m - info['r']
    return qv, istar, red

# ---------- canonical enumeration for S5 ----------

def d_matrix(st):
    m = st['m']; kk = st['k']; w = st['w']
    d = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            r = (i + j) % m
            d[i][j] = kk[i] + kk[j] + (1 if i + j >= m else 0) - kk[r]
            assert d[i][j] * m == w[i] + w[j] - w[r]
    return d

def canonical_enumerate(st, target_eta):
    m = st['m']; d = d_matrix(st); e = st['e']
    out = []
    # Case A: lam0 = 1, lam_i in {0,1}
    for mask in range(1 << (m - 1)):
        lam = tuple([1] + [(mask >> (i - 1)) & 1 for i in range(1, m)])
        info = ideal_info_maybe(st, lam)
        if info is not None and info['eta'] == target_eta and info['r'] < e:
            out.append(('A', None, lam, info))
    # Case B: lam0>=2, min_{i>=1} lam_i=0, p=least zero
    for p in range(1, m):
        bounds = [10**9] * m
        bounds[p] = 0
        for j in range(1, m):
            r = (p + j) % m
            bounds[r] = min(bounds[r], d[p][j])
        if bounds[0] < 2:
            continue
        ranges = []
        for i in range(m):
            if i == 0:
                ranges.append(range(2, bounds[i] + 1))
            elif i == p:
                ranges.append((0,))
            else:
                ranges.append(range(1 if i < p else 0, bounds[i] + 1))
        for lam in itertools.product(*ranges):
            info = ideal_info_maybe(st, lam)
            if info is not None and info['eta'] == target_eta and info['r'] < e:
                out.append(('B', p, tuple(lam), info))
    out.sort(key=lambda z: z[2])
    return out

def main():
    cert = {}
    # 1. S5 semigroup
    k5 = (0, 1, 2, 1, 1, 2, 2, 2, 2, 2)
    st = semsg_stats(k5)
    assert st['m'] == 10 and st['c'] == 20 and st['q'] == 2 and st['rho'] == 0
    assert st['e'] == 5 and st['s'] == 5 and st['ell'] == 5 and st['g'] == 15
    assert st['P'] == [10, 11, 13, 14, 29]
    assert st['R'] == [2, 5, 6, 7, 8]
    assert st['W'] == 5
    assert (st['e'] + 1) * (st['ell'] + 2) - 2 * st['c'] == 2
    cert['S5'] = {kk: (list(vv) if isinstance(vv, tuple) else vv)
                  for kk, vv in st.items() if kk != 'dec'}
    cert['S5']['w'] = st['w']

    # 2. Explicit equality ideal E with lam=(2,2,1,2,2,0,1,1,1,1)
    lam = (2, 2, 1, 2, 2, 0, 1, 1, 1, 1)
    info = ideal_info(st, lam)
    assert info['r'] == 4 < st['e'] == 5
    assert info['delta'] == 13 and info['alpha'] == 10 and info['eta'] == 2
    assert info['H'] == 2 and info['G'] == 23 and info['slack'] == 93
    assert info['minimal_vals'] == [20, 25, 32, 37]
    # new H identity: H = (e-1)c - (e+1) sum_{p=1}^{m-1} (k_p - q_p)
    qv, istar, red = qvector_from_ideal(st, info)
    assert qv == [0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
    assert istar == 9 and red == 6
    hsum = sum(st['k'][p] - qv[p] for p in range(1, st['m']))
    assert hsum == st['g'] - info['eta'] == 13
    assert info['H'] == (st['e'] - 1) * st['c'] - (st['e'] + 1) * hsum == 2
    cert['witness'] = {
        'k': list(k5), 'lam': list(lam), 'cvec': info['cvec'],
        'minimal_generators_B': info['minimal_vals'],
        'r': info['r'], 'e': st['e'], 'm': st['m'], 'q': st['q'],
        'delta': info['delta'], 'alpha': info['alpha'], 'eta': info['eta'],
        'H_margin': info['H'], 'G_margin': info['G'], 'slack': info['slack'],
        'qvector': qv, 'istar': istar, 'red': red, 'hsum': hsum,
        'contradicts_C2': True, 'contradicts_C1': True,
    }
    # direct statements refuted
    assert st['q'] == 2 and st['e'] < st['m'] and info['r'] < st['e']
    assert info['eta'] >= 2 and info['H'] == 2   # refutes C2 (q=2 => eta=1)
    # not one of S3, S4 and not the sharp eta=1 family
    assert k5 not in [(0,3,3,1,1,1,2,2), (0,3,3,1,1,1,1,1,2,2,2)]

    # 3. complete canonical equality list over S5 (H=2 iff eta=2)
    # H_margin(eta) = H_margin(2) + (e+1)(eta-2) = 2 + 6(eta-2)
    assert st['e'] + 1 == 6
    rows = canonical_enumerate(st, 2)
    assert len(rows) == 10, len(rows)
    cert['canonical_eta2_rows'] = []
    for case, p, lam2, inf in rows:
        assert inf['H'] == 2 and inf['eta'] == 2 and inf['r'] == 4 < 5
        # verify identity and qvector for every row
        qv2, istar2, red2 = qvector_from_ideal(st, inf)
        assert sum(qv2) == 2
        hsum2 = sum(st['k'][q] - qv2[q] for q in range(1, st['m']))
        assert inf['H'] == (st['e'] - 1) * st['c'] - (st['e'] + 1) * hsum2
        cert['canonical_eta2_rows'].append({
            'case': case, 'p': p, 'lam': list(lam2), 'r': inf['r'],
            'delta': inf['delta'], 'alpha': inf['alpha'], 'eta': inf['eta'],
            'H_margin': inf['H'], 'minimal_generators_B': inf['minimal_vals'],
            'qvector': qv2, 'red': red2,
        })
    # lam is one of them
    assert any(list(lam2) == list(lam) for _, _, lam2, _ in rows)
    # shift invariance check for t=1,2 on first row (exact)
    lam0 = rows[0][2]
    for t in (1, 2):
        lamt = tuple(x + t for x in lam0)
        infot = ideal_info(st, lamt)
        assert infot['r'] == rows[0][3]['r'] and infot['eta'] == rows[0][3]['eta']
        assert infot['H'] == rows[0][3]['H']
        assert infot['delta'] == rows[0][3]['delta'] + t * 10
        assert infot['alpha'] == rows[0][3]['alpha'] + t * 10

    # 4. exact q-vector eta=2 existence criterion confirms the witness
    # For S5, q=2, eta=2 equality iff H(2)=2 and some valid q-vector sum 2
    # has red>s (here qvector [0,0,0,0,1,0,0,0,0,1], red=6>s=5).
    assert red == 6 > st['s'] == 5

    cert['status'] = 'ALL CHECKS PASSED'
    cert['summary'] = {
        'new_sporadic_semigroup': 'S5: m=10, k=(0,1,2,1,1,2,2,2,2,2)',
        'refutes': ['C2 (q=2 equality forces eta=1)',
                    'C1 (only S3/S4 sporadic eta=2 equality sems)'],
        'canonical_equality_orbits': 10,
    }
    out = Path(__file__).with_name('certificate.json')
    out.write_text(json.dumps(cert, indent=2, sort_keys=False) + '\n')
    print('ALL CHECKS PASSED')
    print('S5: m=10 q=2 e=5 s=5 ell=5 c=20 g=15 P=[10,11,13,14,29]')
    print('witness lam=(2,2,1,2,2,0,1,1,1,1): r=4<e=5, eta=2, H_margin=2, G_margin=23, slack=93')
    print('qvector=[0,0,0,0,1,0,0,0,0,1], red=6>s=5, hsum=13')
    print('canonical eta=2 equality rows over S5:', len(rows))
    print('certificate written to', out)

if __name__ == '__main__':
    main()
