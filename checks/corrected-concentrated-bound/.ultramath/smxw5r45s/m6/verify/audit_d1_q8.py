#!/usr/bin/env python3
"""Independent exact verification of m1 (d1)'s q=8 all-profile certificates.

61,466 LP duals (type/level/band relaxation, w=1..8) + 58 branch trees
(binary z-support with big-M (C), and x-integrality branches for cap<=1 x).
Exact integer/Fraction arithmetic, separate implementation.
"""
from fractions import Fraction as F
from math import comb, gcd
from itertools import combinations_with_replacement
import json, os, sys, time
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from audit_lp_certs import Model, B as B_comb, cell_list, profiles

Q = 8


def Kfun(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n


def build_int(n, p6, lam, mu, op):
    lam_num, lam_den = lam.numerator, lam.denominator

    def fl(x):
        return x.numerator // x.denominator

    def ce(x):
        return -((-x.numerator) // x.denominator)
    Lp = sum((j - 1) * p6[j - 1] for j in range(1, 7))
    b = {1: p6[0] - 1}
    for j in range(2, 7):
        b[j] = p6[j - 1]
    support = [u for u in range(1, 7) if b[u] > 0]
    types = []
    for r in range(2, Q + 1):
        for cu in combinations_with_replacement(support, r):
            cnt = {}
            for u in cu:
                cnt[u] = cnt.get(u, 0) + 1
            cap = 1
            for u, k in cnt.items():
                cap *= comb(b[u] + k - 1, k)
            n1 = cnt.get(1, 0)
            S = sum(cu)
            c1 = n1 + 1 - r
            if c1 >= 0:
                tmin = S + fl(F(c1) * lam)
            else:
                tmin = S + fl(F(c1) * mu)
            tmax = S + ce(F(r) - F(r - 1) * lam) - 1
            lo = max(r, tmin, 2)
            hi = min(Q, tmax)
            if lo <= hi:
                types.append((r, tuple(sorted(cnt.items())), cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)
    c_scaled = [(n * (Q - j) - Q) * lam_den + lam_num for (ti, j) in vars_]
    extra_num = 1 if op else 0
    const_denlam = (Kfun(Q, n) - n * Lp) * lam_den + lam_num * n + extra_num
    rows = []

    def add(d, ub):
        dd = {k: v for k, v in d.items() if v != 0}
        if dd:
            rows.append((dd, int(ub)))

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
            add({i: 1 for i in byr[r]}, B_comb(n, r))
    pfull = [0] * (Q + 1)
    for j in range(1, 7):
        pfull[j] = p6[j - 1]

    def h1(w):
        return sum(pfull[j] for j in range(1, min(w, 7) + 1)) - 1

    def hrow(w, r):
        return {i: 1 for i, (ti, j) in enumerate(vars_)
                if types[ti][0] == r and r <= j <= min(Q, r + w - 1)}
    for w in range(1, Q + 1):  # d1 uses 1..8
        H1 = h1(w)
        for r in range(2, Q + 1):
            cur = hrow(w, r)
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = hrow(w, r - 1)
                e = {}
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r * v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    return rows, c_scaled, const_denlam, lam_den, N


def check_cert(row):
    n = row['n']
    p = tuple(row['p'])
    assert len(p) == 6 and sum(p) == n
    lam = F(row['lam'])
    mu = F(row['mu'])
    op = bool(row['op'])
    rows, c_scaled, const_denlam, lam_den, N = build_int(n, p, lam, mu, op)
    y = {}
    for idx, num, den in row['y']:
        assert 0 <= idx < len(rows), ('row idx', idx, len(rows))
        assert den > 0
        y[idx] = y.get(idx, F(0)) + F(num, den)
    if y:
        D = lam_den
        for v in y.values():
            D = D * v.denominator // gcd(D, v.denominator)
        yiD = [0] * len(rows)
        for idx, v in y.items():
            assert v <= 0, ('dual sign', idx, v)
            yiD[idx] = v.numerator * (D // v.denominator)
        acc = [0] * N
        dualD = 0
        for i, yiv in enumerate(yiD):
            if yiv == 0:
                continue
            d, ub = rows[i]
            for k, v in d.items():
                acc[k] += v * yiv
            dualD += yiv * ub
        scale = D // lam_den
        for k in range(N):
            assert acc[k] <= c_scaled[k] * scale, ('dual infeasible', n, p, lam, mu, op, k, acc[k], c_scaled[k] * scale)
        lbD = const_denlam * scale + dualD
    else:
        D = lam_den
        lbD = const_denlam
    lb_stored = F(row['lower_num'], row['lower_den'])
    assert lbD * lb_stored.denominator == lb_stored.numerator * D, (n, p, lam, mu, op, lbD, D, lb_stored)
    assert lb_stored > F(-1)
    return (n, p, row['lam'], row['mu'], op, lb_stored)


def process_chunk(args):
    base, fn, start, end = args
    seen = []
    minlb = None
    path = os.path.join(base, fn)
    cnt = 0
    for line in open(path):
        if not line.strip():
            continue
        row = json.loads(line)
        res = check_cert(row)
        seen.append(res[:5])
        lb = res[5]
        if minlb is None or lb < minlb:
            minlb = lb
        cnt += 1
    return cnt, minlb, seen


def verify_lp(base):
    # count lines and split into chunks
    files = ['certs/q8_lp_n3_5.jsonl', 'certs/q8_lp_n6_8.jsonl']
    tasks = []
    for fn in files:
        nlines = sum(1 for _ in open(os.path.join(base, fn)))
        chunks = 8
        step = (nlines + chunks - 1) // chunks
        # our worker reads whole file each time? modify worker to take line range
        tasks.append((base, fn, nlines))
    # simpler: use line ranges by reading file in parent and dispatching chunks of rows
    allrows = []
    for fn in files:
        with open(os.path.join(base, fn)) as f:
            for line in f:
                if line.strip():
                    allrows.append(json.loads(line))
    print('LP certs total', len(allrows), flush=True)
    parts = [allrows[i::4] for i in range(4)]
    with Pool(4) as pool:
        results = pool.map(check_cert_list, parts)
    seen = []
    minlb = None
    cnt = 0
    for rs, mlb in results:
        seen.extend(rs)
        cnt += len(rs)
        if mlb is not None and (minlb is None or mlb < minlb):
            minlb = mlb
    assert cnt == len(allrows)
    return seen, cnt, minlb


def check_cert_list(rows):
    seen = []
    minlb = None
    for row in rows:
        res = check_cert(row)
        seen.append(res[:5])
        lb = res[5]
        if minlb is None or lb < minlb:
            minlb = lb
    return seen, minlb


def verify_trees(base, expected):
    trees = json.load(open(os.path.join(base, 'certs/q8_trees.json')))
    seen = []
    mintree = None
    for rec in trees:
        n = rec['n']
        p = tuple(rec['p'])
        assert len(p) == 6 and sum(p) == n
        lam = F(rec['lam'])
        mu = F(rec['mu'])
        op = bool(rec['op'])
        m = Model()
        m.build_base(8, p, alpha=None, lam=lam, mu=mu, bound_mode='q7small', wmax=8)
        extra = F(1) if (op and lam == 0) else (F(1, lam.denominator) if op else F(0))
        m.const += extra
        m.add_capacity_C(8, p)
        caps = [m.types[ti][2] for ti, j in m.vars]

        def verify_node(node, fixed):
            kind = node[0]
            if kind == 'LEAF':
                yp = [(idx, F(num, den)) for idx, num, den in node[1]]
                # exact dual with fixed variables (both x and z)
                N, TOT = m.N, m.TOT
                y = {}
                for ri, val in yp:
                    assert 0 <= ri < len(m.rows)
                    assert val <= 0
                    y[ri] = y.get(ri, F(0)) + val
                acc = [F(0)] * TOT
                dualobj = F(0)
                for ri, yy in y.items():
                    d, ub = m.rows[ri]
                    rhs = ub
                    for k, v in d.items():
                        if k in fixed:
                            rhs -= v * F(fixed[k])
                        else:
                            acc[k] += yy * v
                    dualobj += yy * rhs
                for k in range(TOT):
                    if k in fixed:
                        continue
                    assert acc[k] <= m.c[k], ('tree dual infeasible', k, acc[k], m.c[k])
                lb = m.const + dualobj + sum(m.c[k] * F(v) for k, v in fixed.items())
                assert lb > F(-1), ('leaf bound', lb)
                return lb
            elif kind == 'BRANCH':
                i = int(node[1])
                assert 0 <= i < m.TOT, ('branch var', i, m.TOT)
                if i < m.N:
                    assert caps[i] <= 1, ('x branch cap>1', i, caps[i])
                else:
                    assert i - m.N < m.P
                l0 = verify_node(node[2], {**fixed, i: 0})
                l1 = verify_node(node[3], {**fixed, i: 1})
                return min(l0, l1)
            else:
                raise AssertionError(('bad node', kind))

        lb = verify_node(rec['tree'], {})
        key = (n, p, rec['lam'], rec['mu'], op)
        seen.append(key)
        if mintree is None or lb < mintree[0]:
            mintree = (lb, key)
    print('trees verified:', len(trees), 'min tree lb:', mintree)
    return seen


def main():
    t0 = time.time()
    base = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..'))
    base = os.path.join(base, '.ultramath/smxw5r45s/m1')
    expected = set()
    cells = cell_list(8)
    for n in range(3, 9):
        for p in profiles(n, 8):
            for lam, mu, op in cells:
                expected.add((n, p, str(lam), str(mu), bool(op)))
    print('expected cases', len(expected))
    seen, cnt, minlp = verify_lp(base)
    print('LP certs verified', cnt, 'min LP lb', minlp, flush=True)
    treeseen = verify_trees(base, expected)
    allseen = seen + treeseen
    assert len(allseen) == len(set(allseen)), ('duplicates', len(allseen), len(set(allseen)))
    assert set(allseen) == expected, ('coverage mismatch', len(allseen), len(expected),
                                      list(expected - set(allseen))[:3], list(set(allseen) - expected)[:3])
    print('coverage OK:', len(allseen), 'cases =', cnt, 'LP +', len(treeseen), 'trees')
    assert minlp > F(-1)
    print('d1 q=8 audit PASSED in %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
