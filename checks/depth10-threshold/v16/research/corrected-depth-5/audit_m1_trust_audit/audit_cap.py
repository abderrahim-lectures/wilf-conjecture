#!/usr/bin/env python3
"""Independent from-scratch exact audit of the cap certificates (175 records,
q=17..26) and the exact cap table q=17..200 (19228 records).

Only Python stdlib int / Fraction arithmetic; no import from the audited
packages.  Row ordering of the cap LP dual certificate is a data-format
convention, reconstructed from the mathematical LP definition:
  variables lambda_{r,w}, r=2..q, w=1..W_r=q+1-r (lex order);
  objective F = const + c.lambda  with the formula (F);
  rows per variable (lex order): lambda<=1; lambda_{r,w}<=lambda_{r,w+1};
  lambda_{r,w}<=lambda_{r-1,w}; lambda_{r,w}<=eta_{r,w} (if eta<1).
"""
import os, sys, json, hashlib, random
from math import comb
from fractions import Fraction as F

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

def Br(n, r):
    return comb(n + r - 2, r)

def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Slack(q, n):
    return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))

# ---------------------------------------------------------------- cap LP model
def cap_model(q, n, J):
    """Independent construction of the cap LP A x <= b, x >= 0.
    Returns (N, c, const, rows) with rows a list of (dict, Fraction ub)."""
    idx = {}
    for r in range(2, q + 1):
        for w in range(1, q + 2 - r):
            idx[(r, w)] = len(idx)
    N = len(idx)
    c = [0] * N
    const = -(n - 1) * n - comb(n + q - 3, q - 1)
    for r in range(2, q + 1):
        Wr = q + 1 - r
        Brr = Br(n, r)
        c[idx[(r, Wr)]] += q * Brr
        if Wr - 1 >= 1:
            c[idx[(r, Wr - 1)]] -= q * Brr
            if r <= q - 1:
                c[idx[(r, Wr - 1)]] -= (n - 1) * Brr
    rows = []
    for r in range(2, q + 1):
        for w in range(1, q + 2 - r):
            i = idx[(r, w)]
            rows.append(({i: 1}, F(1)))
            if (r, w + 1) in idx:
                rows.append(({i: 1, idx[(r, w + 1)]: -1}, F(0)))
            if (r - 1, w) in idx:
                rows.append(({i: 1, idx[(r - 1, w)]: -1}, F(0)))
            Pw = n - 1 if w < J else n
            h1 = Pw - 1
            cap = F(0) if h1 <= 0 else F(comb(h1 + r - 1, r), Br(n, r))
            if cap < 1:
                rows.append(({i: 1}, cap))
    return N, c, const, rows

# ----------------------------------------------------- chain/layer-cake bound
def CH_layer(q, n, J):
    """Exact layer-cake upper bound on max_{C(q,n,J)} F, from the definition."""
    gammas = []
    caps = []
    for r in range(2, q + 1):
        Wr = q + 1 - r
        Brr = Br(n, r)
        for w, kind in ((Wr, 'b'), (Wr - 1, 'a')):
            if kind == 'a' and r == q:
                continue
            Pw = n - 1 if w < J else n
            caps.append(F(comb(Pw + r - 2, r), Brr))
            gammas.append(q * Brr if kind == 'b' else -(q + n - 1) * Brr)
    L = len(gammas)
    S = [0] * (L + 1)
    M = [None] * L
    cur = None
    for i in range(L):
        S[i + 1] = S[i] + gammas[i]
        cur = caps[i] if cur is None else min(cur, caps[i])
        M[i] = cur
    bps = sorted(set(M), reverse=True)
    if bps[-1] != 0:
        bps.append(F(0))
    tot = F(0)
    for hi, lo in zip(bps, bps[1:]):
        K = 0
        for k in range(1, L + 1):
            if M[k - 1] >= hi:
                K = k
        best = 0
        for k in range(1, K + 1):
            if S[k] > best:
                best = S[k]
        tot += best * (hi - lo)
    return F(-(n - 1) * n - comb(n + q - 3, q - 1)) + tot

def main():
    out = {}
    # ---------------- 175 cap dual certificates ----------------
    cert_path = os.path.join(ROOT, '.ultramath', 'smxxp7k8a', 'm6', 'certs', 'cap_certs.jsonl')
    tab_path = os.path.join(ROOT, '.ultramath', 'smxxp7k8a', 'm6', 'out', 'cap_table.json')
    recs = [json.loads(l) for l in open(cert_path) if l.strip()]
    assert len(recs) == 175, len(recs)
    tab = json.load(open(tab_path))
    seen = set()
    dual_ok = 0
    max_bound_minus_slack = None
    duplicates = 0
    for rec in recs:
        q, n, J = rec['q'], rec['n'], rec['J']
        assert 17 <= q <= 26 and 3 <= n <= q - 2
        assert (q, n) not in seen
        seen.add((q, n))
        sl = Slack(q, n)
        assert rec['slack'] == sl, ('slack', q, n, rec['slack'], sl)
        N, c, const, rows = cap_model(q, n, J)
        acc = [F(0)] * N
        dobj = F(0)
        used = set()
        for ri, num, den in rec['mu']:
            assert isinstance(ri, int) and 0 <= ri < len(rows) and den > 0
            if ri in used:
                duplicates += 1
            used.add(ri)
            mu = F(num, den)
            assert mu >= 0, ('negative mul', q, n)
            d, ub = rows[ri]
            dobj += mu * ub
            for k, a in d.items():
                acc[k] += mu * a
        for k in range(N):
            assert acc[k] >= c[k], ('dual infeasible', q, n, k, acc[k], c[k])
        bound = F(const) + dobj
        assert bound == F(rec['bound'][0], rec['bound'][1]), ('bound mismatch', q, n)
        assert bound <= sl, ('bound > slack', q, n, bound, sl)
        # agreement with cap_table.json
        t = tab[str(q)][str(n)]
        assert t['Jmin'] == J and t['slack'] == sl and t['bound'] == str(bound), ('table', q, n)
        gap = sl - bound
        if max_bound_minus_slack is None or gap < max_bound_minus_slack[0]:
            max_bound_minus_slack = (gap, q, n)
        dual_ok += 1
    expected = {(q, n) for q in range(17, 27) for n in range(3, q - 1)}
    assert seen == expected
    print(f'CAP DUAL CERTS PASS: {dual_ok}/175 exact duals, bound<=Slack; duplicate-row mults={duplicates}')
    print(f'  min (Slack - bound) = {max_bound_minus_slack[0]} at (q,n)={max_bound_minus_slack[1:]}')
    print(f'  cap_certs SHA256 = {sha256_file(cert_path)}')

    # ---------------- cap table q=17..200 ----------------
    ext_path = os.path.join(PKG, 'audit_m6_chain_margin', 'out', 'cap_table_ext_17_200.jsonl')
    ext = [json.loads(l) for l in open(ext_path) if l.strip()]
    assert len(ext) == 19228, len(ext)
    seen = {}
    residual_tot = {}
    jmin_n3_formula_ok = True
    for r in ext:
        q, n, J = r['q'], r['n'], r['J']
        assert 17 <= q <= 200 and 3 <= n <= q - 2
        assert (q, n) not in seen
        seen[(q, n)] = r
        sl = Slack(q, n)
        assert r['slack'] == sl, ('ext slack', q, n)
        ch = CH_layer(q, n, J)
        assert ch == F(r['ch'][0], r['ch'][1]), ('ch', q, n, J)
        assert ch <= sl, ('ch>slack', q, n, J, ch, sl)
        assert r['resid'] == comb(n + J - 3, J - 2) - 1, ('resid', q, n)
        if J >= 3:
            assert r['ch_prev'] is not None
            chp = CH_layer(q, n, J - 1)
            assert chp == F(r['ch_prev'][0], r['ch_prev'][1]), ('ch_prev', q, n)
            assert chp > sl, ('not minimal', q, n, J)
        else:
            assert r['ch_prev'] is None
        if q <= 26:
            # agreement with the 175 dual bounds where present
            key = str(q)
            if key in tab and str(n) in tab[key]:
                t = tab[key][str(n)]
                assert t['Jmin'] == J and F(t['bound']) == ch, ('cap table agree', q, n)
        if n == 3:
            # observed formula ceil((2q+8)/3) = (2q+10)//3
            if J != (2 * q + 10) // 3:
                jmin_n3_formula_ok = False
        residual_tot[q] = residual_tot.get(q, 0) + r['resid']
    expected = {(q, n) for q in range(17, 201) for n in range(3, q - 1)}
    assert set(seen) == expected
    print(f'CAP TABLE PASS: {len(ext)}/19228 records re-derived by layer-cake trajectory.')
    print('  residual totals:', {q: residual_tot[q] for q in (23, 24, 25, 26)})
    assert residual_tot[23] == 2204 and residual_tot[24] == 2642
    assert residual_tot[25] == 3608 and residual_tot[26] == 2916
    print('  boundary support-{1,2} counts 2q-3 at q=23..26:', [2*q-3 for q in (23,24,25,26)])
    print('  observed J_min(q,3)==ceil((2q+8)/3) for 17<=q<=200:', jmin_n3_formula_ok)
    print(f'  cap_table_ext SHA256 = {sha256_file(ext_path)}')

    # cross-check CH_layer against the closed-form identity on a deterministic sample
    # (closed form from the chain lemma: M_r prefix maxima, theta_r)
    def H(q, n, r):
        return q * comb(n + r - 2, r) - (n - 1) * comb(n + r - 2, r - 1) + n * (n - 1)
    def CH_closed(q, n, J):
        r0 = q + 1 - J
        def th(r):
            if r > q:
                return F(0)
            return F(1) if r <= r0 else F(n - 2, n + r - 2)
        M = [0] * (q + 1)
        cur = 0
        for r in range(2, q + 1):
            cur = max(cur, H(q, n, r))
            M[r] = cur
        tot = M[r0] * (F(1) - th(r0 + 1))
        for r in range(r0 + 1, q + 1):
            tot += M[r] * (th(r) - th(r + 1))
        return F(-(n - 1) * n - comb(n + q - 3, q - 1)) + tot
    rng = random.Random(20261222)
    for _ in range(60):
        q = rng.randint(17, 200); n = rng.randint(3, q - 2); J = rng.randint(2, q - 1)
        assert CH_layer(q, n, J) == CH_closed(q, n, J)
    print('  CH_layer == CH_closed on 60 random (q,n,J): OK')

    assert sha256_file(ext_path) == 'e134bcc80a43dac1dcc05ee236d83a9a994bdb5c55d0f128aed05a66de42c798'
    assert sha256_file(cert_path) == 'b5411835caff175430667f48dcc6cf131532b5b3da201c900c68ab7a1bbd0966'
    out['cap_duals'] = {'records': 175, 'passed': dual_ok,
                        'sha256': sha256_file(cert_path),
                        'min_slack_minus_bound': str(max_bound_minus_slack[0])}
    out['cap_table_ext'] = {'records': 19228, 'sha256': sha256_file(ext_path),
                            'residual_totals_q23_26': [residual_tot[q] for q in (23,24,25,26)],
                            'jmin_q3_formula_ok': jmin_n3_formula_ok}
    json.dump(out, open(os.path.join(HERE, 'out_cap.json'), 'w'), indent=1, sort_keys=True)
    print('AUDIT_CAP PASSED')

if __name__ == '__main__':
    main()
