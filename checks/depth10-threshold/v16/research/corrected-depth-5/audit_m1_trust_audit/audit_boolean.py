#!/usr/bin/env python3
"""Independent from-scratch exact audit of the Boolean truncation-defect
certificates: m5 (q=17..200 scan), m3 (q=4..200 table, threshold data,
digest), and the m6 interval log up to q=300.  Python int only.
"""
import os, json, hashlib
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
_root=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
ROOT = _root if os.path.isdir(os.path.join(_root,'.ultramath')) else os.path.abspath(os.path.join(HERE,'..','..','..'))
PKG = os.path.join(_root,'v14','research','corrected-depth-4')
if not os.path.isdir(PKG):
    PKG = os.path.join(ROOT,'research','corrected-depth-4')

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 16), b''):
            h.update(chunk)
    return h.hexdigest()

def Bfun(q, n):
    if q < 1:
        return 0
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Delta(q, n):
    return Phi(q, n) - Bfun(q, n)

def Slack(q, n):
    return Delta(q, n) - Delta(q - 1, n)

def Fk(q, n, k):
    return (q * comb(n + k - 2, k) - (n - 1) * comb(n + k - 2, k - 1)
            - comb(n + q - 3, q - 1))

def maxF(q, n):
    b = comb(n + q - 3, q - 1)
    return max((q * comb(n + k - 2, k) - (n - 1) * comb(n + k - 2, k - 1) - b)
               for k in range(2, q + 1))

def MnoB(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)

def cond(q, n):
    mf = maxF(q, n)
    nb = MnoB(q, n)
    sl = Slack(q, n)
    return (max(mf, nb) <= sl), mf, nb, sl

def main():
    out = {}
    # ---------- main table over q=4..200, n=2..q+5 ----------
    hold = {}
    MX = {}
    SL = {}
    for q in range(4, 201):
        hs = []
        for n in range(2, q + 6):
            h, mf, nb, sl = cond(q, n)
            hold[(q, n)] = h
            MX[(q, n)] = mf
            SL[(q, n)] = sl
            if h:
                hs.append(n)
        hold[q] = hs
    main_cells = sum(q + 4 for q in range(4, 201))
    print(f'Recomputed (BT) on q=4..200, n=2..q+5: {main_cells} cells')

    # ---------- m3 certificate checks ----------
    m3 = json.load(open(os.path.join(PKG, 'audit_m3_boolean', 'certificate.json')))
    q4_60 = {str(q): hold[q] for q in range(4, 61)}
    assert m3['q4_60_hold_sets'] == q4_60, 'q4_60 hold sets mismatch'
    small_holds = {}
    small_fails = {}
    h = hashlib.sha256()
    cells61 = 0
    for q in range(61, 201):
        lo = (q + 3) // 2
        hs = []; fs = []
        for n in range(2, q + 6):
            mf = MX[(q, n)]; sl = SL[(q, n)]; ish = hold[(q, n)]
            h.update(f'{q},{n},{mf},{sl},{int(ish)}\n'.encode())
            cells61 += 1
            if n < lo:
                (hs if ish else fs).append(n)
        small_holds[str(q)] = hs
        small_fails[str(q)] = fs
    assert cells61 == 18830 == m3['extended_table_cells']
    assert h.hexdigest() == m3['extended_table_sha256'], 'extended digest mismatch'
    assert m3['small_n_holds_q61_QMAX'] == small_holds
    assert m3['small_n_fails_q61_QMAX'] == small_fails
    # sharp threshold n=3..20
    for n in range(3, 21):
        T = (n - 1) * (n - 2)
        def c_at(qq):
            if qq >= 4:
                return cond(qq, n)
            return cond(qq, n)
        rec = {'T': T, 'holds_at_T': bool(c_at(T)[0]),
               'holds_after': [bool(c_at(T + s)[0]) for s in (1, 2, 3)]}
        assert m3['sharp_threshold_n3_20'][str(n)] == rec, ('threshold', n, rec)
        if n >= 5:
            assert c_at(T)[1] == c_at(T)[3]
            assert all(c_at(T + s)[1] > c_at(T + s)[3] for s in (1, 2, 3))
    # fixed-n hold sets n=2..15
    for n in range(2, 16):
        hs = [q for q in range(max(4, n + 1), 201) if hold[(q, n)]]
        assert m3['fixed_n_hold_sets_n2_15_q_le_QMAX'][str(n)] == hs, ('fixed n', n)
    print('M3 CERTIFICATE PASS: q4_60 sets, 18830-cell digest %s, thresholds, fixed-n sets'
          % h.hexdigest()[:16])

    # ---------- m5 certificate checks ----------
    m5 = json.load(open(os.path.join(PKG, 'audit_m5_boolean', 'certificate.json')))
    total = 0; interval_ok = True; large_ok = True; boundary_fail = True
    small_m5 = {}
    for q in range(17, 201):
        lo = (q + 3) // 2
        for n in range(lo, q - 1):
            total += 1
            if not hold[(q, n)]: interval_ok = False
        for n in range(q + 1, q + 6):
            total += 1
            if not hold[(q, n)]: large_ok = False
        for n in (q - 1, q):
            total += 1
            if hold[(q, n)]: boundary_fail = False
        if q >= 61:
            total += (lo - 2)
            small_m5[str(q)] = [n for n in range(2, lo) if hold[(q, n)]]
    assert total == 19886 == m5['total_cells'], (total, m5['total_cells'])
    assert (m5['q_min'], m5['q_max'], m5['extra_large'], m5['big_q_min']) == (17, 200, 5, 61)
    assert m5['interval_all_hold'] is True and interval_ok
    assert m5['large_all_hold'] is True and large_ok
    assert m5['boundary_all_fail'] is True and boundary_fail
    assert m5['small_holds'] == small_m5
    print(f'M5 CERTIFICATE PASS: total_cells={total}, all flags and small_holds match')

    # ---------- exact finite identities/formulas ----------
    # large n: q>=5, n=q+1..q+5: maxF=0=Slack ; q=4 fails with Slack=-n(n-1)/2
    for q in range(5, 201):
        for n in range(q + 1, q + 6):
            assert MX[(q, n)] == 0 == SL[(q, n)]
    for n in range(5, 202):
        h4, mf4, nb4, sl4 = cond(4, n)
        assert h4 is False and mf4 >= 0 and sl4 == -n * (n - 1) // 2 and mf4 > sl4
    # interval equality q>=17, ceil((q+2)/2)<=n<=q-2
    for q in range(17, 201):
        lo = (q + 3) // 2
        for n in range(lo, q - 1):
            assert MX[(q, n)] == SL[(q, n)] == Fk(q, n, q - 2)
            u = comb(n + q - 4, q - 3)
            num = u * ((q - n) * (n - 2) + q - 1)
            assert num % ((q - 1) * (q - 2)) == 0
            assert num // ((q - 1) * (q - 2)) == SL[(q, n)]
    # boundary formulas
    for q in range(5, 201):
        assert SL[(q, q)] == 0 and MX[(q, q)] == comb(2 * (q - 2), q - 2) // (q - 1)
        val = 2 * comb(2 * q - 5, q - 3) // (q - 1)
        assert MX[(q, q - 1)] == val
        if q >= 7:
            assert SL[(q, q - 1)] == val - (q - 1) ** 2
    for q in range(4, 201):
        assert MX[(q, 2)] == q - 3
        assert SL[(q, 2)] == -1 + ((q - 3) ** 2) // 4 - ((q - 4) ** 2) // 4
    # identities F(q,q-1)=0, F(q,q)=-C, MnoB<F(q,q)
    for q in range(4, 201):
        for n in range(2, q + 6):
            assert Fk(q, n, q - 1) == 0
            assert Fk(q, n, q) == -comb(n + q - 3, q - 1)
            assert MnoB(q, n) < Fk(q, n, q)
    print('FINITE FORMULA CHECKS PASS: large-n, interval, boundary, n=2, identities q<=200')

    # ---------- cross-check with the m6 cap table: Jmin=2 vs (BT) ----------
    ext = [json.loads(l) for l in open(os.path.join(PKG, 'audit_m6_chain_margin', 'out',
                                                    'cap_table_ext_17_200.jsonl')) if l.strip()]
    bad = 0; ncmp = 0
    for r in ext:
        q, n, J = r['q'], r['n'], r['J']
        if 3 <= n <= q - 2:
            ncmp += 1
            if (J == 2) != hold[(q, n)]:
                bad += 1
                if bad <= 5:
                    print('  J=2/(BT) mismatch', q, n, J, hold[(q, n)])
    print(f'CROSS-CHECK Jmin==2 <=> (BT) on {ncmp} cells q=17..200: mismatches={bad}')
    assert bad == 0

    # ---------- m6 interval log q=17..300 ----------
    cells = 0
    fails = 0
    below_fail = 0
    for q in range(17, 301):
        lo = (q + 3) // 2
        for n in range(lo, q - 1):
            cells += 1
            if not cond(q, n)[0]:
                fails += 1
        for n in range(2, lo):
            if not cond(q, n)[0]:
                below_fail += 1
    # n=2 fails for every q>=4 (verified above), so the q=17..300 n=2 cells add 284
    below_fail_n2 = below_fail - (300 - 17 + 1)
    print(f'M6 INTERVAL q=17..300: cells={cells}, failures={fails}, '
          f'failing cells below interval (n>=3)={below_fail_n2}')
    assert cells == 21868 and fails == 0 and below_fail_n2 == 6401
    out['m6_interval_below_fail_n_ge_3'] = below_fail_n2

    # verify the m3/m5 SHA256SUMS manifests
    nman = 0
    for sub, fn in [('audit_m3_boolean', 'SHA256SUMS'), ('audit_m5_boolean', 'SHA256SUMS.txt')]:
        d = os.path.join(PKG, sub)
        for line in open(os.path.join(d, fn)):
            line = line.strip()
            if not line:
                continue
            hh, name = line.split(None, 1)
            assert sha256_file(os.path.join(d, name.strip())) == hh, (sub, name)
            nman += 1
    print(f'M3/M5 SHA256SUMS MANIFESTS PASS: {nman} files hash-verified')
    out['manifest_entries'] = nman

    out.update({
        'main_cells_q4_200': main_cells,
        'm3_extended_cells': cells61,
        'm3_extended_sha256': h.hexdigest(),
        'm5_total_cells': total,
        'jmin2_iff_BT_cells': ncmp,
        'jmin2_iff_BT_mismatches': bad,
        'sha256': {
            'm3_certificate': sha256_file(os.path.join(PKG, 'audit_m3_boolean', 'certificate.json')),
            'm5_certificate': sha256_file(os.path.join(PKG, 'audit_m5_boolean', 'certificate.json')),
            'm3_table': sha256_file(os.path.join(PKG, 'audit_m3_boolean', 'table_q61_200_small_n.json')),
        }
    })
    json.dump(out, open(os.path.join(HERE, 'out_boolean.json'), 'w'), indent=1, sort_keys=True)
    print('AUDIT_BOOLEAN PASSED')

if __name__ == '__main__':
    main()
