#!/usr/bin/env python3
"""Independent exact audit of q=10 base-relaxation dual certificates.

Reconstructs the base LP from the definitions in results/depth9-all-profiles.md
section 2.1 (q=10 parameterisation) with fractions.Fraction only (no floats),
checks every dual certificate y <= 0, A^T y <= c, the exact weak-duality lower
bound on G_10 = W_0 - Phi_10(n), coverage of all non-concentrated profiles
(p_1..p_8), p_1>=1, sum p_j = n, and all 56 rho/m Farey cells (denominators
<= 9), and finally the top-layer propagation inequality for p_9>0.

Certificate file format (gzip JSONL), one record per profile-cell:
  {"n": n, "p": [p1..p8], "lam": "a/b", "mu": "c/d", "op": 0/1,
   "y": [[row_index, numerator, denominator], ...], "lb": [num, den]}
where lb is the claimed exact lower bound on G_10 (W_0 - Phi_10(n)).

Usage: python3 audit_q10.py CERT.jsonl.gz [--procs K] [--conc]
"""
from fractions import Fraction as F
from math import comb, gcd
from itertools import product
import sys, os, gzip, json, argparse, time
from multiprocessing import Pool

Q = 10
NLEV = Q - 2  # p_1..p_8

# Farey breakpoints of order 9 in [0,1]
BPS = sorted(set(F(a, b) for b in range(1, Q) for a in range(b + 1)))
assert len(BPS) == 29, len(BPS)

def ffloor(x):
    return x.numerator // x.denominator

def fceil(x):
    return -((-x.numerator) // x.denominator)

def Phi(n, q=None):
    q = Q if q is None else q
    return n * n - comb(n + q - 2, q - 1)

def Bfun(n, q=None):
    q = Q if q is None else q
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def Kfun(n, q=None):
    q = Q if q is None else q
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n

def cell_list():
    out = []
    for i in range(len(BPS) - 1):
        a, b = BPS[i], BPS[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def profiles(n):
    """p_1+...+p_8 = n, p_1 >= 1."""
    def rec(level, rem):
        if level == NLEV:
            yield (rem,)
            return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def profile_data(p):
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, Q - 1))
    b = {1: p[0] - 1}
    for j in range(2, Q - 1):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    return n, Lp, b

def enumerate_types(p):
    """Multisets of r>=2 active levels with weighted level sum S <= Q+r-1."""
    n, Lp, b = profile_data(p)
    supports = sorted(b)
    cand = []
    for r in range(2, Q + 1):
        Smax = Q + r - 1
        def rec(idx, rem, S, cnt):
            if rem == 0:
                n1 = cnt.get(1, 0)
                c1 = n1 + 1 - r
                cap = 1
                for u, k in cnt.items():
                    cap *= comb(b[u] + k - 1, k)
                cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(supports):
                return
            if S + rem * supports[idx] > Smax:
                return
            u = supports[idx]
            nxt = supports[idx + 1] if idx + 1 < len(supports) else 1
            for k in range(rem + 1):
                S2 = S + u * k
                if k > 0:
                    cnt[u] = cnt.get(u, 0) + k
                if S2 + (rem - k) * nxt <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    if cnt[u] == k:
                        del cnt[u]
                    else:
                        cnt[u] -= k
        rec(0, r, 0, {})
    return n, Lp, b, cand

def build_model(p, lam, mu, is_open, pdata=None):
    if pdata is None:
        pdata = enumerate_types(p)
    n, Lp, b, cand = pdata
    fl_lam = {c: ffloor(F(c) * lam) for c in range(-Q, Q + 2)}
    fl_mu = {c: ffloor(F(c) * mu) for c in range(-Q, Q + 2)}
    tmax_add = {r: fceil(F(r) - F(r - 1) * lam) - 1 for r in range(2, Q + 1)}
    types = []
    for (r, cntt, cap, S, c1) in cand:
        tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
        tmax = S + tmax_add[r]
        lo = max(r, tmin, 2)
        hi = min(Q, tmax)
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
    const = F(Kfun(n)) - n * Lp + lam * n + extra
    coeff = [F(n * (Q - j) - Q) + lam for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, ub))
    bytype = {}
    for i, (ti, j) in enumerate(vars_):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype:
            add({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, Q + 1):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    pfull = {j: p[j - 1] for j in range(1, Q - 1)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, Q - 1) + 1)) - 1
    Hcache = {(r, w): {} for w in range(1, Q + 1) for r in range(2, Q + 1)}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(max(1, j - r + 1), Q + 1):
            Hcache[(r, w)][i] = 1
    for w in range(1, Q + 1):
        H1 = h1(w)
        for r in range(2, Q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r * v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    return dict(const=const, c=coeff, rows=rows, N=N, n=n, p=tuple(p),
                lam=lam, mu=mu, is_open=is_open, Lp=Lp)

def verify_dual(model, y_sparse, target=F(-1)):
    N = model['N']; M = len(model['rows'])
    acc = {}
    dobj = F(0)
    seen = set()
    for item in y_sparse:
        ri, num, den = item
        if ri in seen:
            raise AssertionError(('duplicate row', ri))
        seen.add(ri)
        if ri < 0 or ri >= M:
            raise AssertionError(('row out of range', ri, M))
        yi = F(num, den)
        if yi > 0:
            raise AssertionError(('positive dual', ri, yi))
        d, ub = model['rows'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    for k in range(N):
        if acc.get(k, F(0)) > model['c'][k]:
            raise AssertionError(('dual infeasible', k, acc.get(k, F(0)), model['c'][k]))
    lb = model['const'] + dobj
    if target is not None and lb <= target:
        raise AssertionError(('bound <= target', lb, target))
    return lb

def parse_cell(lam_s, mu_s):
    def one(s):
        if '/' in s:
            a, b = s.split('/')
            return F(int(a), int(b))
        return F(int(s))
    return one(lam_s), one(mu_s)

def chunk_worker(args):
    recs = args
    out = []
    cache = {}
    for r in recs:
        n = r['n']; p = tuple(r['p'])
        lam, mu = parse_cell(r['lam'], r['mu'])
        op = bool(r['op'])
        pdata = cache.get(p)
        if pdata is None:
            pdata = enumerate_types(p)
            if len(cache) > 4:
                cache.clear()
            cache[p] = pdata
        model = build_model(p, lam, mu, op, pdata=pdata)
        lb = verify_dual(model, r['y'], target=None)
        stored = F(r['lb'][0], r['lb'][1])
        if stored != lb:
            raise AssertionError(('stored lb mismatch', n, p, r['lam'], r['mu'], r['op'], lb, stored))
        out.append((n, p, r['lam'], r['mu'], bool(r['op']), lb))
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cert')
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--nlo', type=int, default=3)
    ap.add_argument('--nhi', type=int, default=10)
    ap.add_argument('--include-conc', action='store_true')
    ap.add_argument('--part', default='0/1')
    ap.add_argument('--margins-out', default=None)
    ap.add_argument('--q', type=int, default=10)
    a = ap.parse_args()
    global Q, NLEV, BPS
    Q = a.q
    NLEV = Q - 2
    BPS = sorted(set(F(a1, b1) for b1 in range(1, Q) for a1 in range(b1 + 1)))
    t0 = time.time()
    recs = []
    with gzip.open(a.cert, 'rt') as f:
        for line in f:
            line = line.strip()
            if line:
                recs.append(json.loads(line))
    print('loaded', len(recs), 'records in %.1fs' % (time.time() - t0), flush=True)
    # coverage check
    cells = cell_list()
    pi, pk = map(int, a.part.split('/'))
    expected = set()
    idx = 0
    for n in range(a.nlo, a.nhi + 1):
        for p in profiles(n):
            take = (idx % pk == pi)
            idx += 1
            if not take:
                continue
            if not a.include_conc and all(x == 0 for x in p[1:]):
                continue
            for (lam, mu, op) in cells:
                expected.add((n, p, str(lam), str(mu), op))
    seen = set()
    per = {}
    minB = None
    # process in chunks
    chunks = []
    CH = 4000
    for i in range(0, len(recs), CH):
        chunks.append(recs[i:i + CH])
    with Pool(a.procs) as pool:
        for res in pool.imap_unordered(chunk_worker, chunks, chunksize=1):
            for (n, p, lam_s, mu_s, op, lb) in res:
                key = (n, p, lam_s, mu_s, op)
                if key in seen:
                    raise AssertionError(('duplicate case', key))
                seen.add(key)
                shift = Phi(n) - Bfun(n)
                lbB = lb + shift
                if n not in per or lbB < per[n][0]:
                    per[n] = (lbB, key)
                if minB is None or lbB < minB[0]:
                    minB = (lbB, key)
    missing = expected - seen
    extra = seen - expected
    if missing or extra:
        raise AssertionError(('coverage mismatch', len(seen), len(expected),
                              list(missing)[:3], list(extra)[:3]))
    print('COVERAGE OK:', len(seen), 'cases (n=%d..%d)' % (a.nlo, a.nhi))
    for n in sorted(per):
        print('per n %d: min lb(W0-B_Q) = %s = %.6f at %s' % (
            n, per[n][0], float(per[n][0]), per[n][1]))
    print('min lb(W0-B_Q) overall =', minB[0], float(minB[0]), 'at', minB[1])
    assert minB[0] > -1, ('FAILED bound', minB)
    print('EXACT VERIFICATION PASSED (all lb > -1, hence W_0 >= B_10(n) by integrality)')
    # top-layer propagation with certified margins
    margins = {1: F(0), 2: F(0) - Bfun(2)}
    for n in per:
        margins[n] = per[n][0]
    ok = True
    worst = {}
    for n in range(2, 11):
        for pp in range(1, n):
            nU = n - pp
            if nU not in margins:
                continue
            req = F(Bfun(n) - Bfun(nU) - Phi(n) + Phi(nU)) - F(pp * (3 * pp + 1), 2)
            if margins[nU] < req:
                ok = False
                print('PROPAGATION FAIL', nU, pp, margins[nU], req)
            if nU not in worst or req > worst[nU]:
                worst[nU] = req
    print('top-layer required per nU:', {k: str(v) for k, v in sorted(worst.items())})
    print('certified margins (this file only):', {k: str(v) for k, v in sorted(margins.items())})
    if ok:
        print('TOP-LAYER PROPAGATION CHECK PASSED on this file\'s margins (n<=10)')
    else:
        print('TOP-LAYER PROPAGATION INCOMPLETE on this file\'s margins')
    if a.margins_out:
        json.dump({str(k): [v[0].numerator, v[0].denominator] for k, v in per.items()},
                  open(a.margins_out, 'w'))
    print('time %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
