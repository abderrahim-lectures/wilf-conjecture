#!/usr/bin/env python3
"""Independent exact verifier for m6's cap-window certificates and the
residual/boundary profile dual certificates (q=17..QMAX).

Reuses the independent model implementation of
research/corrected-q1112/verify_certs.py (which does not import the LP
generators), and re-implements the cap LP verification from scratch.
All assertions use Python int / fractions.Fraction only.
"""
import sys, os, json, gzip, time
sys.dont_write_bytecode = True
from math import comb
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(HERE, '../../../..'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
import verify_certs as V

# memoize the independent profile_data (pure function of (p,q)) to speed serial verification
_orig_profile_data = V.profile_data
_profile_cache = {}
def _cached_profile_data(p, q):
    key = (tuple(p), q)
    v = _profile_cache.get(key)
    if v is None:
        v = _orig_profile_data(p, q)
        _profile_cache[key] = v
    return v
V.profile_data = _cached_profile_data

SKIP_RESIDUAL = {17: {3, 4, 5, 6, 8}}  # covered by m1_q17_n3_6 / m1_q17_n8


def Br(n, r):
    return comb(n + r - 2, r)


def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def Slack(q, n):
    return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))


def Fqk(q, n, k):
    return (q - k) * comb(n + k - 2, k) - comb(n + q - 3, q - 1)


def noB(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)


def boolean_pass(q, n):
    mx = max([Fqk(q, n, k) for k in range(2, q + 1)] + [noB(q, n)])
    return mx <= Slack(q, n)


def build_cap_model_independent(q, n, J):
    """Independent rebuild of the cap LP."""
    Pfun = lambda w: n - 1 if w < J else n
    idx = {}
    for r in range(2, q + 1):
        for w in range(1, q + 2 - r):
            idx[(r, w)] = len(idx)
    N = len(idx)
    c = [0] * N
    const = -(n - 1) * n - comb(n + q - 3, q - 1)
    for r in range(2, q + 1):
        Wr = q + 1 - r
        c[idx[(r, Wr)]] += q * Br(n, r)
        if Wr - 1 >= 1:
            c[idx[(r, Wr - 1)]] -= q * Br(n, r)
            if r <= q - 1:
                c[idx[(r, Wr - 1)]] -= (n - 1) * Br(n, r)
    rows = []
    for (r, w), i in idx.items():
        rows.append(({i: 1}, F(1)))
        if (r, w + 1) in idx:
            rows.append(({i: 1, idx[(r, w + 1)]: -1}, F(0)))
        if (r - 1, w) in idx:
            rows.append(({i: 1, idx[(r - 1, w)]: -1}, F(0)))
        h1 = Pfun(w) - 1
        cap = F(0) if h1 <= 0 else F(comb(h1 + r - 1, r), Br(n, r))
        if cap < 1:
            rows.append(({i: 1}, cap))
    return c, const, rows, N


def check_cap_record(rec):
    q, n, J = rec['q'], rec['n'], rec['J']
    c, const, rows, N = build_cap_model_independent(q, n, J)
    acc = [F(0)] * N
    val = F(const)
    seen = set()
    for item in rec['mu']:
        ri, num, den = item
        assert 0 <= ri < len(rows) and ri not in seen and den > 0 and num >= 0
        seen.add(ri)
        mu = F(num, den)
        d, ub = rows[ri]
        val += mu * ub
        for k, a in d.items():
            acc[k] += mu * F(a)
    for k in range(N):
        assert acc[k] >= F(c[k]), ('dual infeasible', q, n, J, k, acc[k], c[k])
    assert val <= Slack(q, n), ('bound exceeds slack', q, n, J, val, Slack(q, n))
    assert F(rec['bound'][0], rec['bound'][1]) == val, ('bound mismatch', q, n, J)
    return val


def compositions(total, length, prefix_min1):
    if length == 1:
        yield (total,)
        return
    if prefix_min1:
        for p1 in range(1, total + 1):
            for tail in compositions(total - p1, length - 1, False):
                yield (p1,) + tail
    else:
        for v in range(total + 1):
            for tail in compositions(total - v, length - 1, False):
                yield (v,) + tail


def expected_profiles(q, n, entry):
    out = set()
    if n in (q - 1, q):
        for p2 in range(1, n):
            out.add(tuple([n - p2, p2] + [0] * (q - 4)))
        return out
    J = entry['Jmin']
    if J and J > 2 and n not in SKIP_RESIDUAL.get(q, set()):
        for comp in compositions(n, J - 1, True):
            if comp[0] == n:
                continue  # concentrated handled by concentrated all-depth theorem
            out.add(tuple(comp) + (0,) * (q - 2 - (J - 1)))
    return out


def cells_for_q(q):
    return [(str(lam), str(mu), int(op)) for lam, mu, op in V.cell_list(q)]


def main():
    T = json.load(open(os.path.join(ROOT, 'out', 'cap_table.json')))
    qs = sorted(int(x) for x in T.keys())
    qmax_check = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
    qs_file = [q for q in qs if q <= qmax_check]
    # 1. verify cap certs
    caps = {}
    for line in open(os.path.join(ROOT, 'certs', 'cap_certs.jsonl')):
        rec = json.loads(line)
        key = (rec['q'], rec['n'])
        assert key not in caps, ('dup cap', key)
        caps[key] = rec
    print('cap certificates:', len(caps))
    for q in qs:
        for n in range(3, q - 1):
            key = (q, n)
            assert key in caps, ('missing cap cert', key)
            v = check_cap_record(caps[key])
            ent = T[str(q)][str(n)]
            assert caps[key]['J'] == ent['Jmin']
            assert v == F(ent['bound']), ('table bound mismatch', key)
    print('CAP CERTIFICATES EXACTLY VERIFIED for q=%d..%d' % (qs[0], qs[-1]))
    print('cap_max_over_slack:')
    for q in qs:
        worst = None
        for n in range(3, q - 1):
            sl = Slack(q, n)
            v = F(caps[(q, n)]['bound'][0], caps[(q, n)]['bound'][1])
            gap = sl - v
            if worst is None or gap < worst[0]:
                worst = (gap, n)
        print('  q=%2d min(Slack-bound)=%s at n=%d' % (q, worst[0], worst[1]))
    # 2. verify profile records
    grand_records = 0
    grand_profiles = 0
    for q in qs_file:
        fns = [os.path.join(ROOT, 'certs', 'new_q%d.jsonl.gz' % q)]
        extra_fn = os.path.join(ROOT, 'certs', 'new_q%d_extra.jsonl.gz' % q)
        if os.path.exists(extra_fn):
            fns.append(extra_fn)
        recs_by_p = {}
        nrec = 0
        for fn in fns:
            if not os.path.exists(fn):
                print('WARNING missing file', fn)
                continue
            with gzip.open(fn, 'rt') as f:
                for line in f:
                    rec = json.loads(line)
                    assert rec['q'] == q
                    p = tuple(rec['p'])
                    n = sum(p)
                    assert rec['n'] == n and len(p) == q - 2 and p[0] >= 1
                    nrec += 1
                    if rec['mode'] == 'free':
                        lb = V.check_free(rec, q)
                        key = (p, 'free')
                    elif rec['mode'] == 'cell':
                        lb = V.check_cell(rec, q)
                        key = (p, rec['lam'], rec['mu'], rec['op'])
                    else:
                        raise AssertionError(rec['mode'])
                    assert lb > -1, ('lb <= -1', q, p, lb)
                    recs_by_p.setdefault(p, []).append((key, lb))
        cellkeys = cells_for_q(q)
        # expected set
        exp = set()
        for n in range(3, q - 1):
            exp |= expected_profiles(q, n, T[str(q)][str(n)])
        for n in (q - 1, q):
            exp |= expected_profiles(q, n, T[str(q)][str(n)])
        missing = exp - set(recs_by_p)
        extra = set(recs_by_p) - exp
        badcov = 0
        minlb = None
        for p, lst in recs_by_p.items():
            keys = [x[0] for x in lst]
            if len(keys) == 1 and keys[0][1] == 'free':
                pass
            else:
                gotset = set()
                ok = True
                for k in keys:
                    if k[1] == 'free':
                        ok = False
                    else:
                        gotset.add((k[1], k[2], k[3]))
                if (not ok) or gotset != set(cellkeys) or len(keys) != len(cellkeys) or len(set(keys)) != len(keys):
                    badcov += 1
            for k, lb in lst:
                if minlb is None or lb < minlb:
                    minlb = lb
        freec = sum(1 for lst in recs_by_p.values() if len(lst) == 1 and lst[0][0][1] == 'free')
        cellc = sum(len(lst) for lst in recs_by_p.values() if not (len(lst) == 1 and lst[0][0][1] == 'free'))
        print('q=%2d profiles=%4d records=%5d free_profiles=%4d cell_records=%5d missing=%d extra=%d badcov=%d minLB=%s' % (
            q, len(recs_by_p), nrec, freec, cellc, len(missing), len(extra), badcov, minlb))
        assert not missing and not extra and badcov == 0
        grand_records += nrec
        grand_profiles += len(recs_by_p)
    print('PROFILE CERTIFICATES EXACTLY VERIFIED: profiles=%d records=%d' % (grand_profiles, grand_records))
    # 3. Boolean table consistency
    print('Boolean/Slack table:')
    for q in qs_file:
        passed = []
        for n in range(3, q - 1):
            if boolean_pass(q, n):
                passed.append(n)
        # For every non-passing n we need either Jmin>2 (residual handled) or n boundary
        bad = []
        for n in range(3, q - 1):
            if not boolean_pass(q, n):
                ent = T[str(q)][str(n)]
                if n in SKIP_RESIDUAL.get(q, set()):
                    continue
                if not (ent['Jmin'] and ent['Jmin'] > 2):
                    bad.append(n)
        print('  q=%2d boolean_pass=%s' % (q, passed))
        assert not bad, ('uncovered non-passing n', q, bad)
    print('ALL M6 EXACT VERIFICATIONS PASSED')


if __name__ == '__main__':
    main()
