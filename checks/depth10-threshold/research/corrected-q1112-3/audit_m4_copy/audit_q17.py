#!/usr/bin/env python3
"""Clean-room exact audit (m4, d5) of the q=17 profile dual records and the
175 cap certificates (q=17..26).  Independent re-derivation of every LP
model from results/corrected-q1112.md Sec. 3 and corrected-q1112-2 Sec. 7;
no prior verifier module is imported.  Exact int/Fraction only.
"""
import os, sys, json, gzip, time, hashlib
from math import comb, gcd
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import clean_model as C

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
M6 = os.path.join(REPO, '.ultramath', 'smxxp7k8a', 'm6')
CERT_DIR = os.path.join(M6, 'certs')
OUT_DIR = os.path.join(M6, 'out')


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def check_free_record(rec, q, cache=None):
    p = tuple(rec['p'])
    n = rec['n']
    assert rec['q'] == q and len(p) == q - 2 and p[0] >= 1
    assert all(isinstance(v, int) and v >= 0 for v in p) and sum(p) == n
    key = (p, q, 'free')
    m = cache.get(key) if cache is not None else None
    if m is None:
        m = C.build_free(p, q)
        if cache is not None:
            cache[key] = m
    D = rec['D']
    assert isinstance(D, int) and D > 0
    N = m['N']
    acc = [0] * N
    dobj = 0
    seen = set()
    for item in rec['y']:
        assert len(item) == 2
        ri, num = item
        assert isinstance(ri, int) and isinstance(num, int)
        assert 0 <= ri < len(m['rows']) and ri not in seen
        seen.add(ri)
        assert num <= 0
        if num == 0:
            continue
        ids, coefs, ub = m['rows'][ri]
        dobj += num * ub
        for k, a in zip(ids, coefs):
            acc[k] += num * a
    for k in range(N):
        assert acc[k] <= D * m['c_num'][k], ('free dual infeasible', p, k)
    LB = F(m['const']) + F(dobj, D) + C.Phi(q, n) - C.Bfun(q, n)
    assert F(rec['lb'][0], rec['lb'][1]) == LB, ('free lb mismatch', p)
    assert LB > -1, ('free bound <= -1', p, LB)
    return LB


def check_cell_record(rec, q, cache=None):
    p = tuple(rec['p'])
    n = rec['n']
    assert rec['q'] == q and len(p) == q - 2 and p[0] >= 1
    assert all(isinstance(v, int) and v >= 0 for v in p) and sum(p) == n
    lam = F(rec['lam'])
    mu = F(rec['mu'])
    op = bool(rec['op'])
    assert 0 <= lam <= mu <= 1
    key = (p, lam, mu, op, q, 'cell')
    m = cache.get(key) if cache is not None else None
    if m is None:
        m = C.build_cell(p, lam, mu, op, q)
        if cache is not None:
            cache[key] = m
    rows = m['rows']
    N = m['N']
    # common denominator L for the rational dual y (scaled integers yi = num*L/den)
    L = 1
    for item in rec['y']:
        assert len(item) == 3
        ri, num, den = item
        assert isinstance(ri, int) and isinstance(num, int) and isinstance(den, int)
        assert den > 0 and num <= 0
        if num != 0:
            L = L * den // gcd(L, den)
    acc = [0] * N
    dobj = 0
    seen = set()
    for item in rec['y']:
        ri, num, den = item
        assert 0 <= ri < len(rows) and ri not in seen
        seen.add(ri)
        if num == 0:
            continue
        yi = num * (L // den)
        ids, coefs, ub = rows[ri]
        dobj += yi * ub
        for k, a in zip(ids, coefs):
            acc[k] += yi * a
    cd = m['c_den']
    cn = m['c_num']
    for k in range(N):
        assert acc[k] * cd <= L * cn[k], ('cell dual infeasible', p, str(lam), str(mu), op, k)
    LB = m['const'] + F(dobj, L) + C.Phi(q, n) - C.Bfun(q, n)
    assert F(rec['lb'][0], rec['lb'][1]) == LB, ('cell lb mismatch', p, str(lam), str(mu), op)
    assert LB > -1, ('cell bound <= -1', p, str(lam), str(mu), op, LB)
    return LB


def compositions_into(total, parts, first_min=1):
    """Nonnegative compositions of total into `parts` parts with part0>=first_min."""
    def rec(k, rem):
        if k == parts - 1:
            yield (rem,)
            return
        lo = first_min if k == 0 else 0
        for v in range(lo, rem + 1):
            for tail in rec(k + 1, rem - v):
                yield (v,) + tail
    yield from rec(0, total)


def expected_profiles_q17():
    """Profiles required at q=17: n=9 residual Jmin=5 (164) and boundary
    n=16,17 support-{1,2} with p2>=1 (15+16=31)."""
    q = 17
    exp = set()
    for c in compositions_into(9, 4, 1):
        if c == (9, 0, 0, 0):
            continue
        exp.add(c + (0,) * (q - 2 - 4))
    for n in (16, 17):
        for p2 in range(1, n):
            exp.add((n - p2, p2) + (0,) * (q - 4))
    return exp


def check_q17_profiles(verbose=True):
    t0 = time.time()
    recs = []
    for fn in ['new_q17.jsonl.gz', 'new_q17_extra.jsonl.gz']:
        with gzip.open(os.path.join(CERT_DIR, fn), 'rt') as f:
            for line in f:
                recs.append(json.loads(line))
    assert len(recs) == 5442, len(recs)
    cache = {}
    byp = {}
    minlb = None
    minlb_which = None
    for i, rec in enumerate(recs):
        if rec['mode'] == 'free':
            lb = check_free_record(rec, 17, cache)
            key = None
        elif rec['mode'] == 'cell':
            lb = check_cell_record(rec, 17, cache)
            key = (F(rec['lam']), F(rec['mu']), bool(rec['op']))
        else:
            raise AssertionError(rec['mode'])
        p = tuple(rec['p'])
        byp.setdefault(p, []).append((rec['mode'], key, lb))
        if minlb is None or lb < minlb:
            minlb = lb
            minlb_which = (p, rec['mode'], rec.get('lam'), rec.get('mu'), rec.get('op'))
        if verbose and (i + 1) % 1000 == 0:
            print(f'  q17 profile records checked {i+1}/{len(recs)} elapsed {time.time()-t0:.1f}s', flush=True)
    exp = expected_profiles_q17()
    got = set(byp)
    missing = exp - got
    extra = got - exp
    assert not missing and not extra, (len(missing), len(extra), list(missing)[:2], list(extra)[:2])
    want_cells = set((a, b, op) for a, b, op in C.cells(17))
    nfree = ncell = 0
    for p, lst in byp.items():
        modes = [x[0] for x in lst]
        if modes == ['free']:
            nfree += 1
        else:
            assert modes == ['cell'] * 160, (p, len(modes), modes[:3])
            keys = [x[1] for x in lst]
            assert len(set(keys)) == 160 and set(keys) == want_cells, ('cell coverage', p)
            ncell += 1
    assert nfree == 162 and ncell == 33, (nfree, ncell)
    assert minlb == 9, minlb
    if verbose:
        print(f'  q17 profiles: {len(byp)} (free {nfree}, cell {ncell}); records {len(recs)}; '
              f'min exact LB = {minlb}; elapsed {time.time()-t0:.1f}s', flush=True)
    return dict(records=len(recs), profiles=len(byp), free_profiles=nfree,
                cell_profiles=ncell, min_lb=str(minlb), minutes=None)


def check_cap_record(rec):
    q, n, J = rec['q'], rec['n'], rec['J']
    assert 17 <= q <= 26 and 3 <= n <= q - 2
    # variables (r,w): 2<=r<=q, 1<=w<=q+1-r, in r-major then w order
    idx = {}
    for r in range(2, q + 1):
        for w in range(1, q + 2 - r):
            idx[(r, w)] = len(idx)
    N = len(idx)
    Br = lambda r: comb(n + r - 2, r)

    # objective F_q(n;lambda) = const + c^T lambda, eq. (7.4)
    c = [0] * N
    const = -(n - 1) * n - comb(n + q - 3, q - 1)
    for r in range(2, q + 1):
        Wr = q + 1 - r
        c[idx[(r, Wr)]] += q * Br(r)
        if Wr - 1 >= 1:
            c[idx[(r, Wr - 1)]] -= q * Br(r)
            if r <= q - 1:
                c[idx[(r, Wr - 1)]] -= (n - 1) * Br(r)

    # rows A lambda <= b in the public order
    def Ph(w):
        return n - 1 if w < J else n

    rows = []
    for (r, w), i in idx.items():
        # 0 <= lambda_{r,w} <= 1 (only upper bound is a row; lambda>=0 is primal sign)
        rows.append(([i], [1], F(1)))
        # lambda_{r,w} <= lambda_{r,w+1}
        if (r, w + 1) in idx:
            rows.append(([i, idx[(r, w + 1)]], [1, -1], F(0)))
        # lambda_{r,w} <= lambda_{r-1,w}
        if (r - 1, w) in idx:
            rows.append(([i, idx[(r - 1, w)]], [1, -1], F(0)))
        # lambda_{r,w} <= eta_hat_{r,w}(J)
        h1v = Ph(w) - 1
        cap = F(0) if h1v <= 0 else F(comb(h1v + r - 1, r), Br(r))
        if cap < 1:
            rows.append(([i], [1], cap))
    acc = [F(0)] * N
    val = F(const)
    seen = set()
    for item in rec['mu']:
        assert len(item) == 3
        ri, num, den = item
        assert isinstance(ri, int) and isinstance(num, int) and isinstance(den, int)
        assert 0 <= ri < len(rows) and ri not in seen and den > 0 and num >= 0
        seen.add(ri)
        mu = F(num, den)
        ids, coefs, ub = rows[ri]
        val += mu * ub
        for k, a in zip(ids, coefs):
            acc[k] += mu * a
    for k in range(N):
        assert acc[k] >= c[k], ('cap dual infeasible', q, n, J, k, str(acc[k]), c[k])
    slack = C.Slack(q, n)
    assert val <= slack, ('cap bound exceeds slack', q, n, J, str(val), slack)
    assert F(rec['bound'][0], rec['bound'][1]) == val, ('cap bound mismatch', q, n, J)
    assert rec['slack'] == slack, ('cap slack mismatch', q, n, J, rec['slack'], slack)
    return q, n, J, val, slack


def check_cap_certs(verbose=True):
    t0 = time.time()
    caps = []
    with open(os.path.join(CERT_DIR, 'cap_certs.jsonl')) as f:
        for line in f:
            caps.append(json.loads(line))
    assert len(caps) == 175, len(caps)
    seen = set()
    minmargin = None
    margins = []
    for rec in caps:
        q, n, J, val, slack = check_cap_record(rec)
        assert (q, n) not in seen
        seen.add((q, n))
        margin = slack - val
        assert margin.denominator == 1 or margin > 0
        margins.append((margin, q, n, J))
        if minmargin is None or margin < minmargin:
            minmargin = margin
    assert seen == set((q, n) for q in range(17, 27) for n in range(3, q - 1)), 'cap coverage'
    # compare with cap_table.json and re-derive the residual counts of Sec. 7.2
    T = json.load(open(os.path.join(OUT_DIR, 'cap_table.json')))
    residual_counts = {}
    for q in range(17, 27):
        tot = 0
        for n in range(3, q - 1):
            row = T[str(q)][str(n)]
            J = row['Jmin']
            assert row['slack'] == C.Slack(q, n), ('table slack', q, n)
            tot += comb(n + J - 3, J - 2) - 1
            # the stored cap certificate for (q,n) must agree with the table
            rec = next(r for r in caps if r['q'] == q and r['n'] == n)
            assert rec['J'] == J, ('Jmin table mismatch', q, n, rec['J'], J)
            assert F(row['bound']) == F(rec['bound'][0], rec['bound'][1]), ('bound table mismatch', q, n)
        residual_counts[q] = tot
    expected_totals = {17: 913, 18: 892, 19: 1264, 20: 1095, 21: 1779,
                       22: 1774, 23: 2204, 24: 2642, 25: 3608, 26: 2916}
    assert residual_counts == expected_totals, (residual_counts, expected_totals)
    # q=17 residual cell sizes and boundary count
    assert T['17']['9']['Jmin'] == 5 and residual_counts[17] == 913
    assert comb(9 + 5 - 3, 5 - 2) - 1 == 164
    assert 2 * 17 - 3 == 31
    # q=17 case split used in Theorem 7.1: Jmin=2 and bound=slack for
    # n in {7,10,...,15}; n=3,4,5,6,8 have Jmin>2; n=9 Jmin=5 strict bound.
    for n in [7] + list(range(10, 16)):
        row = T['17'][str(n)]
        assert row['Jmin'] == 2 and F(row['bound']) == C.Slack(17, n), ('q17 J=2 case', n)
    for n in (3, 4, 5, 6, 8):
        assert T['17'][str(n)]['Jmin'] > 2, ('q17 non-J2', n)
    assert T['17']['9']['Jmin'] == 5 and F(T['17']['9']['bound']) < C.Slack(17, 9)
    # Text-audit remark: the literal hypothesis 'p_j=0 for j>=J' in Sec. 7.1
    # would give P_{J-1}=n, not <= n-1.  Exact witness: q=17,n=9,J=5,
    # profile (1,0,0,8,0^11) has P_4=9>8=n-1.  The actual application in
    # Sec. 7.3 uses the correct complement Jmax>=J (some p_j>0 for j>=J).
    p_witness = (1, 0, 0, 8) + (0,) * 11
    assert sum(p_witness[:4]) == 9 and 9 > 9 - 1
    for c in compositions_into(9, 4, 1):
        if c == (9, 0, 0, 0):
            continue
        assert sum(c) == 9 and 9 > 8
    if verbose:
        print(f'  cap certificates: 175 records, coverage complete; min slack-bound = {minmargin}; '
              f'residual totals {residual_counts}; elapsed {time.time()-t0:.1f}s', flush=True)
    return dict(records=len(caps), min_margin=str(minmargin), residual_totals=residual_counts)


if __name__ == '__main__':
    print('== independent q=17 profile dual audit ==')
    r1 = check_q17_profiles()
    print('== independent cap certificate audit q=17..26 ==')
    r2 = check_cap_certs()
    print('Q17+CAP CLEAN-ROOM AUDIT PASSED')
