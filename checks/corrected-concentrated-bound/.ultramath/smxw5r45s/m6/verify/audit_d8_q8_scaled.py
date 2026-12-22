#!/usr/bin/env python3
"""Independent exact verification of d8's q=8 general-profile scaled LP certs.

Checks:
  * all 61,524 profile-cell cases for q=8, p7=0, n=3..8;
  * 61,520 rational dual certificates in q8_scaled_n*.jsonl (exact integers,
    no floating point);
  * the 4 exceptional profile (n-1,1,0,0,0,0), open cell alpha in (0,1/7)
    cases in q8_scaled_trees.json (exact rational branch trees with (C)).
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


def profiles6(n):
    # p1+...+p6=n, p1>=1
    return list(profiles(n, 8))


def build_int(n, p6, lam, mu, op):
    """Return (rows, c_scaled, const_scaled_denlam, den_lam) with integer entries.

    All row coefficients and right-hand sides are Python ints.  c_scaled[k] =
    den_lam * c_k and const_scaled_denlam = den_lam * const.
    """
    lam_num, lam_den = lam.numerator, lam.denominator
    mu_num, mu_den = mu.numerator, mu.denominator
    Lp = sum((j - 1) * p6[j - 1] for j in range(1, 7))
    b = {1: p6[0] - 1}
    for j in range(2, 7):
        b[j] = p6[j - 1]
    support = [u for u in range(1, 7) if b[u] > 0]
    types = []
    # exact floor/ceil with Fractions but only a few operations per type
    def fl(x):
        return x.numerator // x.denominator
    def ce(x):
        return -((-x.numerator) // x.denominator)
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
    idx = {v: i for i, v in enumerate(vars_)}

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
    for w in range(1, Q):  # 1..7, matching lp_q8_general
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
    # scaling rows (SC)
    bv = {}
    for i, (ti, j) in enumerate(vars_):
        bv.setdefault((types[ti][0], j), []).append(i)
    for r in range(2, Q + 1):
        for u in range(r, Q + 1):
            if not bv.get((r, u)):
                continue
            for k in range(2, Q // r + 1):
                if k * (u - 1) + 1 > Q:
                    d = {}
                    for i in bv[(r, u)]:
                        d[i] = d.get(i, 0) + 1
                    for j in range(k * r, Q + 1):
                        for i in bv.get((k * r, j), []):
                            d[i] = d.get(i, 0) + 1
                    add(d, B_comb(n, k * r))
    return rows, c_scaled, const_denlam, lam_den, N


def check_cert_int(row):
    n = row['n']
    p = tuple(row['p'])
    assert p[-1] == 0 and len(p) == 7 and sum(p) == n
    p6 = p[:6]
    lam = F(row['lam'])
    mu = F(row['mu'])
    op = bool(row['op'])
    rows, c_scaled, const_denlam, lam_den, N = build_int(n, p6, lam, mu, op)
    # dual sparse
    y = {}
    for idx, num, den in row['dual']:
        assert 0 <= idx < len(rows), ('row index', n, p, lam, idx, len(rows))
        assert den > 0
        y[idx] = y.get(idx, F(0)) + F(num, den)
    if row['dual']:
        # common denominator D
        D = lam_den
        for v in y.values():
            D = D * v.denominator // gcd(D, v.denominator)
        D = D * 1  # already multiple of lam_den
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
        assert len(rows) >= 0
        D = lam_den
        lbD = const_denlam
    # compare with stored lb = lb_num/lb_den
    lb_stored = F(row['lb'])
    assert lbD * lb_stored.denominator == lb_stored.numerator * D, (n, p, lam, mu, op, lbD, D, lb_stored)
    assert lb_stored > F(-1), ('lower bound not > -1', n, p, lam, mu, op, lb_stored)
    return (n, p6, row['lam'], row['mu'], op, lb_stored)


def process_file(n):
    root = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..'))
    path = os.path.join(root, f'.ultramath/smxw5r45s/m3/certs/q8_scaled_n{n}.jsonl')
    seen = []
    minlb = None
    cnt = 0
    for line in open(path):
        row = json.loads(line)
        res = check_cert_int(row)
        n_, p6_, lam_s, mu_s, op_, lb = res
        assert n_ == n
        seen.append((n_, p6_, lam_s, mu_s, op_))
        if minlb is None or lb < minlb:
            minlb = lb
        cnt += 1
    return n, cnt, minlb, seen


def verify_trees():
    root = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..'))
    data = json.load(open(os.path.join(root, '.ultramath/smxw5r45s/m3/certs/q8_scaled_trees.json')))
    assert data['q'] == 8
    trees = data['trees']
    assert len(trees) == 4
    out = []
    for tr in trees:
        n = tr['n']
        p = tuple(tr['p'])
        assert p[-1] == 0 and sum(p) == n
        lam = F(tr['lam'])
        mu = F(tr['mu'])
        op = bool(tr['op'])
        m = Model()
        m.build_base(8, p[:6], alpha=None, lam=lam, mu=mu, bound_mode='q7small', wmax=7)
        extra = F(1) if (op and lam == 0) else (F(1, lam.denominator) if op else F(0))
        m.const += extra
        # scaling rows in the same order as lp_q8_general.build_model
        from audit_lp_certs import B as B2
        bv = {}
        for i, (ti, j) in enumerate(m.vars):
            bv.setdefault((m.types[ti][0], j), []).append(i)
        for r in range(2, 9):
            for u in range(r, 9):
                if not bv.get((r, u)):
                    continue
                for k in range(2, 8 // r + 1):
                    if k * (u - 1) + 1 > 8:
                        d = {}
                        for i in bv[(r, u)]:
                            d[i] = d.get(i, 0) + 1
                        for j in range(k * r, 9):
                            for i in bv.get((k * r, j), []):
                                d[i] = d.get(i, 0) + 1
                        m.add_row(d, B2(n, k * r))
        m.add_capacity_C(8, p[:6])

        def verify_node(node, fixed):
            if 'leaf' in node:
                lf = node['leaf']
                ff = {int(k): int(v) for k, v in lf['fixed'].items()}
                for k, v in ff.items():
                    if k not in fixed:
                        raise AssertionError(('leaf fixes non-path variable', k, fixed, ff))
                    if fixed[k] != v:
                        raise AssertionError(('fixed mismatch', k))
                merged = dict(fixed)
                yp = [(idx, F(num, den)) for idx, num, den in lf['dual']]
                lb = check_dual_nofixed(m, merged, yp)
                assert lb > F(-1), ('leaf lb', lb)
                if 'lb' in lf:
                    assert lb == F(lf['lb']), (lb, lf['lb'])
                return lb
            z = int(node['branch'])
            l0 = verify_node(node['0'], {**fixed, z: 0})
            l1 = verify_node(node['1'], {**fixed, z: 1})
            return min(l0, l1)

        def check_dual_nofixed(model, fixed, ypairs):
            N, TOT = model.N, model.TOT
            fixed_vars = {N + z: F(v) for z, v in fixed.items()}
            y_by_row = {}
            for ri, val in ypairs:
                assert 0 <= ri < len(model.rows)
                assert val <= 0
                y_by_row[ri] = y_by_row.get(ri, F(0)) + val
            acc = {}
            dualobj = F(0)
            for ri, y in y_by_row.items():
                row, ub = model.rows[ri]
                rhs = ub
                for k, v in row.items():
                    if k in fixed_vars:
                        rhs -= v * fixed_vars[k]
                    else:
                        acc[k] = acc.get(k, F(0)) + y * v
                dualobj += y * rhs
            for k in range(TOT):
                if k in fixed_vars:
                    continue
                assert acc.get(k, F(0)) <= model.c[k], ('dual infeasible fixed', k, acc.get(k, F(0)), model.c[k])
            # objective contribution of fixed columns (c is zero on z variables)
            objfix = sum(model.c[k] * v for k, v in fixed_vars.items())
            return model.const + dualobj + objfix

        lb = verify_node(tr['tree'], {})
        out.append((n, p, str(lam), str(mu), op, lb))
        print(f"tree n={n}: verified, min leaf lb={lb}")
    return out


def main():
    t0 = time.time()
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', 'certs'):
        # expected coverage
        cells = cell_list(8)
        expected = set()
        for n in range(3, 9):
            for p6 in profiles6(n):
                for lam, mu, op in cells:
                    expected.add((n, p6, str(lam), str(mu), bool(op)))
        print('expected cases', len(expected))
        # multiprocessing over n files
        allseen = []
        minlbs = {}
        with Pool(4) as pool:
            for n, cnt, minlb, seen in pool.imap_unordered(process_file, list(range(3, 9))):
                print(f'n={n}: {cnt} certificates verified; min lb={minlb}', flush=True)
                allseen.extend(seen)
                minlbs[n] = minlb
        # bad cases
        root = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..'))
        badkeys = []
        for n in range(3, 9):
            bad = json.load(open(os.path.join(root, f'.ultramath/smxw5r45s/m3/certs/q8_scaled_bad_n{n}.json')))
            for row in bad:
                p = tuple(row['p'])
                assert p[-1] == 0 and sum(p) == n
                key = (n, p[:6], row['lam'], row['mu'], bool(row['op']))
                badkeys.append(key)
                allseen.append(key)
        assert len(allseen) == len(set(allseen)), ('duplicate cases', len(allseen), len(set(allseen)))
        assert set(allseen) == expected, ('coverage mismatch', len(allseen), len(expected), len(set(allseen) ^ expected))
        print('coverage OK: 61,524 cases =', 61520, 'certificates +', len(badkeys), 'bad trees')
        # check bad keys are the 4 family cases
        expected_bad = set()
        for n in (3, 4, 5, 6):
            expected_bad.add((n, (n - 1, 1, 0, 0, 0, 0), '0', '1/7', True))
        assert set(badkeys) == expected_bad, badkeys
        print('bad cases are exactly the 4 expected family cells.')
    if which in ('all', 'trees'):
        verify_trees()
    print('total time %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
