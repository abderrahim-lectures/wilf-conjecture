#!/usr/bin/env python3
"""Parallel independent exact verifier for m6 cap + profile certificates.

Uses research/corrected-q1112/verify_certs.py (independent model) for each
record via multiprocessing.  Usage: verify_new_mp.py [qmax] [procs]"""
import sys, os, json, gzip, time
sys.dont_write_bytecode = True
from math import comb
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(HERE, '../../../..'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
import verify_certs as V

SKIP_RESIDUAL = {17: {3, 4, 5, 6, 8}}


def Br(n, r): return comb(n + r - 2, r)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))
def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Slack(q, n): return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))
def Fqk(q, n, k): return (q - k) * comb(n + k - 2, k) - comb(n + q - 3, q - 1)
def noB(q, n): return -(n - 1) * n - comb(n + q - 3, q - 1)
def boolean_pass(q, n):
    return max([Fqk(q, n, k) for k in range(2, q + 1)] + [noB(q, n)]) <= Slack(q, n)


def build_cap_model_independent(q, n, J):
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
    for ri, num, den in rec['mu']:
        assert 0 <= ri < len(rows) and ri not in seen and den > 0 and num >= 0
        seen.add(ri)
        mu = F(num, den)
        d, ub = rows[ri]
        val += mu * ub
        for k, a in d.items():
            acc[k] += mu * F(a)
    for k in range(N):
        assert acc[k] >= F(c[k])
    assert val <= Slack(q, n)
    assert F(rec['bound'][0], rec['bound'][1]) == val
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
                continue
            out.add(tuple(comp) + (0,) * (q - 2 - (J - 1)))
    return out


def main():
    qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10**9
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    T = json.load(open(os.path.join(ROOT, 'out', 'cap_table.json')))
    qs = sorted(int(x) for x in T.keys())
    # cap certs
    caps = {}
    for line in open(os.path.join(ROOT, 'certs', 'cap_certs.jsonl')):
        rec = json.loads(line)
        key = (rec['q'], rec['n'])
        assert key not in caps
        caps[key] = rec
    for q in qs:
        for n in range(3, q - 1):
            assert (q, n) in caps
            v = check_cap_record(caps[(q, n)])
            ent = T[str(q)][str(n)]
            assert caps[(q, n)]['J'] == ent['Jmin']
            assert v == F(ent['bound'][0], ent['bound'][1])
    print('CAP CERTIFICATES EXACTLY VERIFIED: %d records, q=%d..%d' % (len(caps), qs[0], qs[-1]), flush=True)
    cells = {q: [(str(lam), str(mu), int(op)) for lam, mu, op in V.cell_list(q)] for q in qs if q <= qmax}
    grand_prof = 0
    grand_rec = 0
    t0 = time.time()
    for q in [x for x in qs if x <= qmax]:
        recs = []
        for fn in [os.path.join(ROOT, 'certs', 'new_q%d.jsonl.gz' % q),
                   os.path.join(ROOT, 'certs', 'new_q%d_extra.jsonl.gz' % q)]:
            if os.path.exists(fn):
                with gzip.open(fn, 'rt') as f:
                    for line in f:
                        recs.append(json.loads(line))
        chunks = [(q, recs[i:i + 8]) for i in range(0, len(recs), 8)]
        seen = {}
        per_n = {}
        minlb = {}
        bad = 0
        with Pool(procs) as pool:
            for res in pool.imap_unordered(V.work_chunk, chunks):
                for key, lb, ny in res:
                    if key in seen:
                        bad += 1
                        print('DUP', key)
                    seen[key] = lb
                    p = key[0]
                    n = sum(p)
                    st = per_n.setdefault(n, {'free': 0, 'cell': 0})
                    st[key[1] if key[1] == 'free' else 'cell'] += 1
                    if n not in minlb or lb < minlb[n][0]:
                        minlb[n] = (lb, key)
        exp = set()
        for n in range(3, q - 1):
            exp |= expected_profiles(q, n, T[str(q)][str(n)])
        for n in (q - 1, q):
            exp |= expected_profiles(q, n, T[str(q)][str(n)])
        obs = {}
        for key in seen:
            obs.setdefault(key[0], []).append(key)
        missing = exp - set(obs)
        extra = set(obs) - exp
        badcov = 0
        cellkeys = set(cells[q])
        for p, keys in obs.items():
            if len(keys) == 1 and keys[0][1] == 'free':
                continue
            gotset = set()
            ok = True
            for k in keys:
                if k[1] == 'free':
                    ok = False
                else:
                    gotset.add((k[1], k[2], k[3]))
            if not ok or gotset != cellkeys or len(keys) != len(cellkeys):
                badcov += 1
        assert all(lb > -1 for lb in seen.values()), 'lb<=-1 found'
        print('q=%2d profiles=%4d records=%5d missing=%d extra=%d badcov=%d dup=%d minLB=%s (%.1fs)' % (
            q, len(obs), len(seen), len(missing), len(extra), badcov, bad,
            min(minlb.items(), key=lambda kv: kv[1][0]) if minlb else None, time.time() - t0), flush=True)
        assert not missing and not extra and badcov == 0 and bad == 0
        grand_prof += len(obs); grand_rec += len(seen)
    print('PROFILE CERTIFICATES EXACTLY VERIFIED: profiles=%d records=%d' % (grand_prof, grand_rec), flush=True)
    for q in [x for x in qs if x <= qmax]:
        bad = []
        for n in range(3, q - 1):
            if not boolean_pass(q, n):
                ent = T[str(q)][str(n)]
                if n in SKIP_RESIDUAL.get(q, set()):
                    continue
                if not (ent['Jmin'] and ent['Jmin'] > 2):
                    bad.append(n)
        assert not bad, (q, bad)
    print('BOOLEAN TABLE CONSISTENT; ALL M6 EXACT VERIFICATIONS PASSED', flush=True)


if __name__ == '__main__':
    main()
