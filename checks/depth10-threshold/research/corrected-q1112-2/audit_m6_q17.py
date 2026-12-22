#!/usr/bin/env python3
"""Coordinator independent audit of member m6's q=17 package (swarm smxxp7k8a).

Verifies, in exact integer/Fraction arithmetic:
  (1) the 175 cap-LP dual certificates for q=17..26 (n=3..q-2) and their
      comparison with Slack_q(n) (valid upper bound on F_q(n;lambda));
  (2) all 5442 profile dual records for q=17 (n=9 residual profiles supported
      in levels 1..4; boundary support-{1,2} p2>=1 at n=16,17), using the
      independent model builder of research/corrected-q1112/verify_certs.py,
      with the FULL dual feasibility check over every variable (including
      variables with zero dual coefficient);
  (3) full coverage: every expected profile has either one free record or the
      complete set of Farey cells, no missing/extra/duplicate records.
All assertions use Python int / fractions.Fraction only.
"""
import sys, os, json, gzip, time
from math import comb
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, os.path.join(HERE, '..', 'corrected-q1112'))
import verify_certs as V
M6 = os.path.join(REPO, '.ultramath', 'smxxp7k8a', 'm6')

def Br(n, r): return comb(n + r - 2, r)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))
def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Slack(q, n): return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))

def build_cap(q, n, J):
    Pfun = lambda w: n - 1 if w < J else n
    idx = {}
    for r in range(2, q + 1):
        for w in range(1, q + 2 - r):
            idx[(r, w)] = len(idx)
    N = len(idx); c = [0] * N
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
        if (r, w + 1) in idx: rows.append(({i: 1, idx[(r, w + 1)]: -1}, F(0)))
        if (r - 1, w) in idx: rows.append(({i: 1, idx[(r - 1, w)]: -1}, F(0)))
        h1 = Pfun(w) - 1
        cap = F(0) if h1 <= 0 else F(comb(h1 + r - 1, r), Br(n, r))
        if cap < 1: rows.append(({i: 1}, cap))
    return c, const, rows, N

def check_cap(rec):
    q, n, J = rec['q'], rec['n'], rec['J']
    c, const, rows, N = build_cap(q, n, J)
    acc = [F(0)] * N; val = F(const); seen = set()
    for ri, num, den in rec['mu']:
        assert 0 <= ri < len(rows) and ri not in seen and den > 0 and num >= 0
        seen.add(ri)
        mu = F(num, den); d, ub = rows[ri]
        val += mu * ub
        for k, a in d.items(): acc[k] += mu * F(a)
    for k in range(N):
        assert acc[k] >= F(c[k]), ('cap dual infeasible', q, n, J, k, acc[k], c[k])
    assert val <= Slack(q, n), ('cap bound exceeds slack', q, n, J, val, Slack(q, n))
    assert F(rec['bound'][0], rec['bound'][1]) == val, ('cap bound mismatch', q, n)
    return q, n, J, val

def check_free_full(rec, q):
    p = tuple(rec['p']); n = sum(p)
    assert rec['q'] == q and rec['n'] == n and len(p) == q - 2 and p[0] >= 1
    model = V.build_free_independent(p, q)
    D = rec['D']; rows = model['rows']; N = model['N']; c = model['c']
    assert isinstance(D, int) and D > 0
    acc = [0] * N; dobj = 0; seen = set()
    for ri, num in rec['y']:
        assert 0 <= ri < len(rows) and ri not in seen and isinstance(num, int) and num <= 0
        seen.add(ri)
        d, ub = rows[ri]; dobj += num * ub
        for k, a in d.items(): acc[k] += num * a
    for k in range(N):
        assert acc[k] <= D * c[k], ('free dual infeasible', q, p, k, acc[k], D * c[k])
    L0 = F(model['const']) + F(dobj, D)
    LB = L0 + (Phi(q, n) - Bfun(q, n))
    assert LB > -1, ('free lb <= -1', q, p, LB)
    assert F(rec['lb'][0], rec['lb'][1]) == LB, ('free lb mismatch', q, p)
    return LB

def check_cell_full(rec, q):
    p = tuple(rec['p']); n = sum(p)
    assert rec['q'] == q and rec['n'] == n and len(p) == q - 2 and p[0] >= 1
    lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
    model = V.build_cell_independent(p, lam, mu, op, q)
    rows = model['rows']; N = model['N']; c = model['c']
    acc = [F(0)] * N; dobj = F(0); seen = set()
    for ri, num, den in rec['y']:
        assert 0 <= ri < len(rows) and ri not in seen and den > 0
        seen.add(ri)
        yi = F(num, den); assert yi <= 0
        d, ub = rows[ri]; dobj += yi * ub
        for k, a in d.items(): acc[k] += yi * a
    for k in range(N):
        assert acc[k] <= c[k], ('cell dual infeasible', q, p, str(lam), str(mu), op, k, acc[k], c[k])
    LB = model['const'] + dobj + (Phi(q, n) - Bfun(q, n))
    assert LB > -1, ('cell lb <= -1', q, p, str(lam), str(mu), op, LB)
    assert F(rec['lb'][0], rec['lb'][1]) == LB, ('cell lb mismatch', q, p)
    return LB

def work(rec):
    q = rec['q']; mode = rec['mode']
    if mode == 'free': return ('free', tuple(rec['p']), None, check_free_full(rec, q))
    else: return ('cell', tuple(rec['p']), (rec['lam'], rec['mu'], rec['op']), check_cell_full(rec, q))

def exp_profiles(q):
    out = set()
    q17 = q
    # cap table gives Jmin; recompute from table file for generality
    T = json.load(open(os.path.join(M6, 'out', 'cap_table.json')))
    # n=9: residual supported in levels 1..Jmin-1 with Jmin from table
    for n in range(3, q - 1):
        J = T[str(q)][str(n)]['Jmin']
        if J and J > 2 and not (q == 17 and n in (3, 4, 5, 6, 8)):
            L = J - 1
            def comps(total, length, p1min):
                if length == 1:
                    yield (total,); return
                if p1min:
                    for p1 in range(1, total + 1):
                        for tail in comps(total - p1, length - 1, False):
                            yield (p1,) + tail
                else:
                    for v in range(total + 1):
                        for tail in comps(total - v, length - 1, False):
                            yield (v,) + tail
            for c in comps(n, L, True):
                if c[0] == n: continue
                out.add(tuple(c) + (0,) * (q - 2 - L))
    for n in (q - 1, q):
        for p2 in range(1, n):
            out.add((n - p2, p2) + (0,) * (q - 4))
    return out

def main():
    t0 = time.time()
    # (1) cap certificates
    caps = []
    for line in open(os.path.join(M6, 'certs', 'cap_certs.jsonl')):
        caps.append(json.loads(line))
    for rec in caps: check_cap(rec)
    print('CAP CERTIFICATES EXACTLY VERIFIED:', len(caps), 'records (q=17..26)', flush=True)
    # (2) profile records
    q = 17
    recs = []
    for fn in ['new_q17.jsonl.gz', 'new_q17_extra.jsonl.gz']:
        with gzip.open(os.path.join(M6, 'certs', fn), 'rt') as f:
            for line in f:
                rec = json.loads(line)
                assert rec['q'] == q
                recs.append(rec)
    print('profile records loaded:', len(recs), 'elapsed', round(time.time() - t0, 1), flush=True)
    t1 = time.time()
    byp = {}
    with Pool(4) as pool:
        for i, (mode, p, key, lb) in enumerate(pool.imap_unordered(work, recs, chunksize=8)):
            byp.setdefault(p, []).append((mode, key, lb))
            if (i + 1) % 1000 == 0:
                print('  checked', i + 1, '/', len(recs), 'elapsed', round(time.time() - t1, 1), flush=True)
    exp = exp_profiles(q)
    missing = exp - set(byp); extra = set(byp) - exp
    badcov = []
    minlb = None
    for p, lst in byp.items():
        modes = [x[0] for x in lst]
        if modes == ['free']:
            pass
        else:
            keys = [x[1] for x in lst]
            if 'free' in modes or len(keys) != len(set(keys)):
                badcov.append(p)
            else:
                got = set(keys)
                want = set((str(lam), str(mu), int(op)) for lam, mu, op in V.cell_list(q))
                if got != want: badcov.append(p)
        for x in lst:
            if minlb is None or x[2] < minlb: minlb = x[2]
    prof_modes = {'free': 0, 'cell': 0}
    for p, lst in byp.items():
        if lst[0][0] == 'free': prof_modes['free'] += 1
        else: prof_modes['cell'] += 1
    print('profiles', len(byp), 'expected', len(exp), 'missing', len(missing), 'extra', len(extra),
          'badcov', len(badcov), 'modes', prof_modes, 'minLB', minlb, flush=True)
    assert not missing and not extra and not badcov, (list(missing)[:3], list(extra)[:3], badcov[:3])
    print('ALL M6 Q=17 PROFILE CERTIFICATES VERIFIED EXACTLY', flush=True)
    print('AUDIT M6 Q17 PASSED; elapsed', round(time.time() - t0, 1), flush=True)

if __name__ == '__main__':
    main()
