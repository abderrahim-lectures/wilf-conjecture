#!/usr/bin/env python3
"""Independent exact verifier for the cell-free p_9>0 certificates at q=10.

Rebuilds the lambda-free relaxation from the definitions (separate code from
gen_free_p9.py), checks coverage of all 12,870 profiles p=(p_1..p_9) with
p_1>=1, sum p_j = 10, p_9>0, and verifies each sparse rational dual:
  y <= 0,  A^T y <= c,  const + sum_i y_i b_i > -1.
"""
import sys, os, gzip, json, time
from fractions import Fraction as F
from math import comb

Q = 10

def Kfun(n):
    return n * (n - 1) * (Q - 1) + comb(n + Q - 2, Q - 1) - n * n

def profile_data(p):
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, Q))
    b = {}
    for j in range(1, Q):
        b[j] = p[j - 1] - 1 if j == 1 else p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    return n, Lp, b

def all_types(p):
    """All multisets of r>=2 active levels with level sum S <= Q+r-1."""
    n, Lp, b = profile_data(p)
    sup = sorted(b)
    res = []
    def dfs(rtot, pos, rem, S, cnt):
        if rem == 0:
            res.append((rtot, tuple(sorted(cnt.items())), S))
            return
        if pos == len(sup):
            return
        u = sup[pos]
        nxt = sup[pos + 1] if pos + 1 < len(sup) else 1
        for k in range(rem + 1):
            if k:
                cnt[u] = cnt.get(u, 0) + k
            S2 = S + u * k
            if S2 + (rem - k) * nxt <= Q + rtot - 1:
                dfs(rtot, pos + 1, rem - k, S2, cnt)
            if k:
                if cnt[u] == k:
                    del cnt[u]
                else:
                    cnt[u] -= k
    for r in range(2, Q + 1):
        dfs(r, 0, r, 0, {})
    return n, Lp, b, res

def build(p):
    n, Lp, b, types_raw = all_types(p)
    # de-duplicate (dfs may revisit the same multiset through different level choices? no)
    seen = set()
    types = []
    for (r, cntt, S) in types_raw:
        if (r, cntt) in seen:
            continue
        seen.add((r, cntt))
        cnt = dict(cntt)
        n1 = cnt.get(1, 0)
        c1 = n1 + 1 - r
        cap = 1
        for u, k in cnt.items():
            cap *= comb(b[u] + k - 1, k)
        lo = max(r, S + min(0, c1), 2)
        hi = min(Q, S + r - 1)
        if lo <= hi:
            types.append((r, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[3], T[4] + 1):
            vars_.append((ti, j))
    const = F(Kfun(n)) - n * Lp
    coeff = [F(n * (Q - j) - Q) for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, int(ub)))
    # type capacities
    for ti, T in enumerate(types):
        d = {i: 1 for i, (tj, j) in enumerate(vars_) if tj == ti}
        if d:
            add(d, T[1])
    # degree caps
    for r in range(2, Q + 1):
        d = {i: 1 for i, (tj, j) in enumerate(vars_) if types[tj][0] == r}
        if d:
            add(d, comb(n + r - 2, r))
    # condensed Macaulay bands
    pfull = {j: p[j - 1] for j in range(1, Q)}
    for w in range(1, Q + 1):
        H1 = sum(pfull.get(j, 0) for j in range(1, min(w, Q - 1) + 1)) - 1
        for r in range(2, Q + 1):
            cur = {i: 1 for i, (tj, j) in enumerate(vars_)
                   if types[tj][0] == r and j <= r + w - 1}
            if r == 2:
                if cur:
                    add({i: 2 for i in cur}, (H1 + 1) * H1)
            else:
                prev = {i: 1 for i, (tj, j) in enumerate(vars_)
                        if types[tj][0] == r - 1 and j <= (r - 1) + w - 1}
                e = {}
                for i in cur:
                    e[i] = e.get(i, 0) + r
                for i in prev:
                    e[i] = e.get(i, 0) - (H1 + r - 1)
                add(e, 0)
    return const, coeff, rows

def verify_record(rec, const, coeff, rows):
    acc = {}
    dobj = F(0)
    for (ri, num, den) in rec['y']:
        if num > 0:
            raise AssertionError(('positive dual', ri))
        if ri < 0 or ri >= len(rows):
            raise AssertionError(('row range', ri, len(rows)))
        yi = F(num, den)
        d, ub = rows[ri]
        dobj += yi * ub
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * a
    for k, v in acc.items():
        if v > coeff[k]:
            raise AssertionError(('infeasible', k, v, coeff[k]))
    return const + dobj

def profiles_p9(n):
    def rec(level, rem):
        if level == Q - 1:
            yield (rem,); return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def main():
    path = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    t0 = time.time()
    expected = set(p for p in profiles_p9(n) if p[-1] > 0)
    seen = set()
    minlb = None
    cnt = 0
    with gzip.open(path, 'rt') as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            p = tuple(rec['p'])
            if p in seen:
                raise AssertionError(('duplicate profile', p))
            seen.add(p)
            if rec['n'] != n:
                raise AssertionError(('n mismatch', p))
            const, coeff, rows = build(p)
            lb = verify_record(rec, const, coeff, rows)
            stored = F(rec['lb'][0], rec['lb'][1])
            if stored != lb:
                raise AssertionError(('stored lb mismatch', p, lb, stored))
            if lb <= -1:
                raise AssertionError(('lb <= -1', p, lb))
            if minlb is None or lb < minlb[0]:
                minlb = (lb, p)
            cnt += 1
    if seen != expected:
        raise AssertionError(('coverage', len(seen), len(expected),
                              list(expected - seen)[:3], list(seen - expected)[:3]))
    print('COVERAGE OK:', cnt, 'profiles (p_9>0, n=%d)' % n)
    print('min exact LB(G_10) =', minlb[0], '= %.3f' % float(minlb[0]), 'at', minlb[1])
    print('EXACT VERIFICATION PASSED (all LB > -1 => W_0 >= B_10(n) by integrality)')
    print('time %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
