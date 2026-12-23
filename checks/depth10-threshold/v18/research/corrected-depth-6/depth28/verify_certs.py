#!/usr/bin/env python3
"""Independent exact verifier for q=11,12 residual base certificates.

Reconstructs the cell-free and cell relaxation models from the definitions
(own implementation, no import of model_free.py or models_Q.py), checks
every stored dual y<=0, A^T y<=c, exact lower bound > -1, stored lb
consistency, and full profile/cell coverage.

Free records use common denominator D: y_i = num_i / D (integers, num_i<=0).
Cell records use FFraction triples [row, num, den].
All checks are exact integer / fractions.Fraction arithmetic.
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from math import comb
from multiprocessing import Pool

def ffloor(x):
    return x.numerator // x.denominator

def fceil(x):
    return -((-x.numerator) // x.denominator)

def Kfun(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def profiles(n, q):
    def rec(level, rem):
        if level == q - 2:
            yield (rem,)
            return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def bps(q):
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))

def cell_list(q):
    B = bps(q)
    out = []
    for i in range(len(B) - 1):
        a, b = B[i], B[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def profile_data(p, q):
    p = tuple(p)
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q - 1))
    b = {1: p[0] - 1}
    for j in range(2, q - 1):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    for r in range(2, q + 1):
        Smax = q + r - 1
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
                if k > 0:
                    cnt[u] = cnt.get(u, 0) + k
                S2 = S + u * k
                if S2 + (rem - k) * nxt <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    if cnt[u] == k:
                        del cnt[u]
                    else:
                        cnt[u] -= k
        rec(0, r, 0, {})
    return n, Lp, b, cand

def build_rows_common(q, n, p, types, vars_):
    """Rows shared by free and cell models (all integer coefficients/ubs)."""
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
    for r in range(2, q + 1):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    pfull = {j: p[j - 1] for j in range(1, q - 1)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
    Hcache = {(r, w): {} for w in range(1, q + 1) for r in range(2, q + 1)}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(max(1, j - r + 1), q + 1):
            Hcache[(r, w)][i] = 1
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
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
    return rows

def build_free_independent(p, q):
    n, Lp, b, cand = profile_data(p, q)
    types = []
    for (r, cntt, cap, S, c1) in cand:
        lo = max(r, S + min(0, c1), 2)
        hi = min(q, S + r - 1)
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    rows = build_rows_common(q, n, p, types, vars_)
    const = Kfun(q, n) - n * Lp
    coeff = [n * (q - j) - q for (ti, j) in vars_]
    return dict(const=const, c=coeff, rows=rows, N=len(vars_), n=n, Lp=Lp)

def build_cell_independent(p, lam, mu, is_open, q):
    n, Lp, b, cand = profile_data(p, q)
    fl_lam = {c: ffloor(F(c) * lam) for c in range(-2 * q, 2 * q + 2)}
    fl_mu = {c: ffloor(F(c) * mu) for c in range(-2 * q, 2 * q + 2)}
    tmax_add = {r: fceil(F(r) - F(r - 1) * lam) - 1 for r in range(2, q + 1)}
    types = []
    for (r, cntt, cap, S, c1) in cand:
        tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
        tmax = S + tmax_add[r]
        lo = max(r, tmin, 2); hi = min(q, tmax)
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    rows = build_rows_common(q, n, p, types, vars_)
    rows = [({k: F(v) for k, v in d.items()}, F(ub)) for d, ub in rows]
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
    const = F(Kfun(q, n)) - n * Lp + lam * n + extra
    coeff = [F(n * (q - j) - q) + lam for (ti, j) in vars_]
    return dict(const=const, c=coeff, rows=rows, N=len(vars_), n=n, Lp=Lp)

def check_free(rec, q):
    p = tuple(rec['p']); n = sum(p)
    assert rec['q'] == q and rec['n'] == n and len(p) == q - 2 and p[0] >= 1
    model = build_free_independent(p, q)
    D = rec['D']
    assert isinstance(D, int) and D > 0
    rows = model['rows']; N = model['N']
    acc = {}
    dobj = 0
    seen = set()
    for item in rec['y']:
        assert len(item) == 2, item
        ri, num = item
        assert isinstance(ri, int) and isinstance(num, int)
        assert 0 <= ri < len(rows) and ri not in seen
        seen.add(ri)
        assert num <= 0
        if num == 0:
            continue
        d, ub = rows[ri]
        dobj += num * ub
        for k, a in d.items():
            acc[k] = acc.get(k, 0) + num * a
    for k in range(N):
        v = acc.get(k, 0)
        ck = D * model['c'][k]
        if v != 0 or ck < 0:
            assert v <= ck, ('dual infeasible', k)
    L0 = F(model['const']) + F(dobj, D)
    shift = Phi(q, n) - Bfun(q, n)
    LB = L0 + shift
    assert LB > -1, ('bound', LB)
    if 'lb' in rec:
        assert F(rec['lb'][0], rec['lb'][1]) == LB, ('lb mismatch', rec['lb'], LB)
    return LB

def check_cell(rec, q):
    p = tuple(rec['p']); n = sum(p)
    assert rec['q'] == q and rec['n'] == n and len(p) == q - 2 and p[0] >= 1
    lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
    model = build_cell_independent(p, lam, mu, op, q)
    rows = model['rows']; N = model['N']
    acc = {}
    dobj = F(0)
    seen = set()
    for item in rec['y']:
        assert len(item) == 3, item
        ri, num, den = item
        assert 0 <= ri < len(rows) and ri not in seen and den > 0
        seen.add(ri)
        yi = F(num, den)
        assert yi <= 0
        d, ub = rows[ri]
        dobj += yi * ub
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * a
    for k in range(N):
        v = acc.get(k, F(0))
        ck = model['c'][k]
        if v != 0 or ck < 0:
            assert v <= ck, ('dual infeasible', k)
    LB = model['const'] + dobj + (Phi(q, n) - Bfun(q, n))
    assert LB > -1, ('bound', LB)
    if 'lb' in rec:
        assert F(rec['lb'][0], rec['lb'][1]) == LB, ('lb mismatch', rec['lb'], LB)
    return LB

def work_chunk(args):
    q, recs = args
    res = []
    for rec in recs:
        p = tuple(rec['p'])
        if rec['mode'] == 'free':
            lb = check_free(rec, q)
            key = (p, 'free')
        elif rec['mode'] == 'cell':
            lb = check_cell(rec, q)
            key = (p, rec['lam'], rec['mu'], rec['op'])
        else:
            raise AssertionError(rec['mode'])
        res.append((key, lb, len(rec['y'])))
    return res

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('q', type=int)
    ap.add_argument('nlo', type=int)
    ap.add_argument('nhi', type=int)
    ap.add_argument('files', nargs='+')
    ap.add_argument('--procs', type=int, default=3)
    ap.add_argument('--max-report', type=int, default=5)
    a = ap.parse_args()
    q = a.q
    recs = []
    for fn in a.files:
        op = gzip.open if fn.endswith('.gz') else open
        with op(fn, 'rt') as f:
            for line in f:
                if line.strip():
                    recs.append(json.loads(line))
    # chunk records
    chunks = [(q, recs[i:i + 20]) for i in range(0, len(recs), 20)]
    t0 = time.time()
    seen = {}
    minLB = {}
    bad = 0
    maxy = 0
    per_n = {}
    with Pool(a.procs) as pool:
        for res in pool.imap_unordered(work_chunk, chunks):
            for key, lb, ny in res:
                p = key[0]
                if key in seen:
                    bad += 1
                    print('DUP', key)
                seen[key] = 1
                maxy = max(maxy, ny)
                n = sum(p)
                st = per_n.setdefault(n, dict(profiles=set(), free=0, cell=0))
                st['profiles'].add(p)
                if key[1] == 'free':
                    st['free'] += 1
                else:
                    st['cell'] += 1
                if n not in minLB or lb < minLB[n][0]:
                    minLB[n] = (lb, key)
    # coverage
    expected = {}  # p -> set of cell keys expected
    cells = cell_list(q)
    cellkeys = [(str(lam), str(mu), int(op)) for lam, mu, op in cells]
    for n in range(a.nlo, a.nhi + 1):
        for p in profiles(n, q):
            expected[tuple(p)] = set(cellkeys)
    # build observed per profile
    obs = {}
    for key in seen:
        p = key[0]
        obs.setdefault(p, []).append(key)
    missing = 0; bad_cov = 0
    for p, ck in expected.items():
        got = obs.get(p, [])
        if not got:
            missing += 1
            continue
        if len(got) == 1 and got[0][1:] == ('free',):
            continue
        # must be all cells exactly
        gotset = set()
        ok = True
        for k in got:
            if k[1] == 'free':
                ok = False
            else:
                gotset.add((k[1], k[2], k[3]))
        if not ok or gotset != {tuple(x) for x in cellkeys} or len(got) != len(cellkeys):
            bad_cov += 1
            if bad_cov <= 5:
                print('BAD COVERAGE', p, len(got))
    extra = [p for p in obs if p not in expected]
    print('q=%d n=%d..%d records=%d profiles_expected=%d profiles_seen=%d free_records=%d cell_records=%d' % (
        q, a.nlo, a.nhi, len(recs), len(expected), len(obs),
        sum(1 for r in recs if r['mode'] == 'free'),
        sum(1 for r in recs if r['mode'] == 'cell')))
    print('missing_profiles=%d bad_coverage=%d extra_profiles=%d dup=%d max_dual_support=%d elapsed=%.1fs' % (
        missing, bad_cov, len(extra), bad, maxy, time.time() - t0))
    ncells = len(cellkeys)
    tot_pc = 0
    print('per-n table (cells=%d):' % ncells)
    for n in sorted(per_n):
        st = per_n[n]
        np = len(st['profiles'])
        cov = st['free'] * ncells + st['cell']
        tot_pc += cov
        lb, key = minLB[n]
        p = key[0]
        extra_info = '' if key[1] == 'free' else ' cell=%s,%s,%s' % key[1:]
        print('  n=%2d profiles=%6d free=%6d cell=%5d profile_cells=%8d/%8d minLB=%s (%.6f) at %s%s' % (
            n, np, st['free'], st['cell'], cov, np * ncells, lb, float(lb), list(p), extra_info))
    print('total profile-cell cases covered (free counted over all %d cells): %d' % (ncells, tot_pc))
    if missing or bad_cov or extra or bad:
        print('COVERAGE/BAD CHECK FAILED')
        raise SystemExit(1)
    print('EXACT VERIFICATION PASSED')
    print('ALL BOUNDS > -1 => W_0 >= B_q(n) by integrality')

if __name__ == '__main__':
    main()
