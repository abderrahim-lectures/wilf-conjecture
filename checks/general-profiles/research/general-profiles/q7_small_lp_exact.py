#!/usr/bin/env python3
"""Independent exact verification of the q=7, n=3,4,5 certificates.

The model is the exact rational band/type/carry relaxation described in
results/general-profiles.md.  No floating point is used: every LP dual and
every tree leaf is checked with fractions.Fraction.

Two kinds of certificates occur in q7_small_lp_certs.json:
  * 'lp'   : a rational dual vector for the type/level/band LP;
  * 'tree' : a branch tree on the binary support variables z_{r,u} of the
             pairwise sumset-capacity constraints (C); leaves carry rational
             duals for the resulting LP.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
import json, sys, time

Q = 7
BPS = sorted(set(F(a, b) for b in range(1, 7) for a in range(b + 1)))

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def profiles(n):
    # p_1+...+p_5=n, p_1>=1 (p_6=0)
    for p1 in range(1, n + 1):
        for p2 in range(n - p1 + 1):
            for p3 in range(n - p1 - p2 + 1):
                for p4 in range(n - p1 - p2 - p3 + 1):
                    p5 = n - p1 - p2 - p3 - p4
                    yield (p1, p2, p3, p4, p5)

def Kfun(n):
    return n * (n - 1) * (Q - 1) + comb(n + Q - 2, Q - 1) - n * n

def cell_list():
    out = []
    for i in range(len(BPS) - 1):
        out.append((BPS[i], BPS[i], False))
        out.append((BPS[i], BPS[i + 1], True))
    return out

def build_model(p, lam, mu, is_open, with_C):
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, 6))
    b = {1: p[0] - 1, 2: p[1], 3: p[2], 4: p[3], 5: p[4]}
    supp = [u for u in range(1, 6) if b[u] > 0]

    types = []
    for r in range(2, Q + 1):
        for cu in combinations_with_replacement(supp, r):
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
                tmin = S + ffloor(F(c1) * lam)
            else:
                tmin = S + ffloor(F(c1) * mu)
            tmax = S + fceil(F(r) - F(r - 1) * lam) - 1
            lo = max(r, tmin, 2)
            hi = min(Q, tmax)
            if lo <= hi:
                types.append((r, tuple(sorted(cnt.items())), cap, S, lo, hi))

    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)

    extra = F(1) if (is_open and lam == 0) else (F(1, lam.denominator) if is_open else F(0))
    const = F(Kfun(n)) - n * Lp + lam * n + extra
    coeff = [F(n * (Q - j) - Q) + lam for (ti, j) in vars_]

    rows = []
    def add(d, ub):
        dd = {i: F(v) for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, F(ub)))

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

    def hdict(r, w):
        return {i: 1 for i, (ti, j) in enumerate(vars_)
                if types[ti][0] == r and r <= j <= min(Q, r + w - 1)}
    def h1(w):
        return sum(b.get(j, 0) for j in range(1, min(w, 5) + 1))
    Hcache = {(r, w): hdict(r, w) for w in range(1, Q) for r in range(2, Q + 1)}
    for w in range(1, Q):
        H1 = h1(w)
        for r in range(2, Q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r * v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)

    bv = {}
    for r in range(2, Q + 1):
        for j in range(r, Q + 1):
            bv[(r, j)] = [i for i, (ti, jj) in enumerate(vars_)
                          if types[ti][0] == r and jj == j]
    pairs = [(r, j) for r in range(2, Q + 1) for j in range(r, Q + 1) if bv[(r, j)]]
    P = len(pairs)
    pid = {pr: k for k, pr in enumerate(pairs)}

    if with_C:
        TOT = N + P
        cvec = coeff + [F(0)] * P
        # beta_{r,j} <= B_r z_{r,j}
        for (r, j) in pairs:
            d = {i: 1 for i in bv[(r, j)]}
            d[N + pid[(r, j)]] = -F(comb(n + r - 2, r))
            add(d, 0)
        for k in range(P):
            add({N + k: 1}, 1)
        Mbig = F(sum(comb(n + r - 2, r) for r in range(2, Q + 1)) + sum(b.values()) + 10)
        strata = []
        for j in range(1, 6):
            if b[j] > 0:
                strata.append((j, 1, None, b[j]))
        for (r, j) in pairs:
            strata.append((j, r, pid[(r, j)], None))
        for ia, (u, r, pia, fixa) in enumerate(strata):
            for ib in range(ia, len(strata)):
                v, s, pib, fixb = strata[ib]
                t = r + s
                Bt = F(comb(n + t - 2, t))
                d = {}
                if t <= Q:
                    for l in range(t, min(Q, u + v - 2) + 1):
                        for i in bv.get((t, l), []):
                            d[i] = d.get(i, 0) + 1
                if r >= 2:
                    for i in bv.get((r, u), []): d[i] = d.get(i, 0) + 1
                if s >= 2:
                    for i in bv.get((s, v), []): d[i] = d.get(i, 0) + 1
                cb = F(fixa if r == 1 else 0) + F(fixb if s == 1 else 0)
                nz = 0
                if r >= 2:
                    d[N + pia] = d.get(N + pia, 0) + Mbig; nz += 1
                if s >= 2:
                    d[N + pib] = d.get(N + pib, 0) + Mbig; nz += 1
                add(d, Bt + 1 - cb + nz * Mbig)
    else:
        TOT = N
        cvec = coeff

    return dict(const=const, c=cvec, rows=rows, N=N, P=P, TOT=TOT,
                vars=vars_, types=types, pairs=pairs, b=b, bv=bv)

def verify_dual(model, fixed, y_pairs, target=F(-1)):
    N, TOT = model['N'], model['TOT']
    fixed = fixed or {}
    fixed_vars = {N + z for z in fixed}
    keep = [i for i in range(TOT) if i not in fixed_vars]
    pos = {old: new for new, old in enumerate(keep)}
    M = len(model['rows'])
    rhs = []
    for d, ub0 in model['rows']:
        r = F(ub0)
        for old, v in d.items():
            if old in fixed_vars:
                r -= v * F(fixed[old - N])
        rhs.append(r)
    acc = [F(0)] * len(keep)
    dualobj = F(0)
    for ri, y in y_pairs:
        if not (0 <= ri < M): raise AssertionError(('row index', ri))
        y = F(y)
        if y > 0: raise AssertionError(('dual sign', ri, y))
        d = model['rows'][ri][0]
        for old, v in d.items():
            if old not in fixed_vars:
                acc[pos[old]] += v * y
        dualobj += y * rhs[ri]
    for old, new in pos.items():
        if acc[new] > model['c'][old]:
            raise AssertionError(('dual infeasible', old, acc[new], model['c'][old]))
    lower = model['const'] + dualobj
    if lower <= target:
        raise AssertionError(('bound too weak', lower, target))
    return lower

def verify_tree(model, tree, fixed=None, target=F(-1)):
    fixed = fixed or {}
    kind = tree[0]
    if kind == 'LEAF':
        yp = [(i, F(s)) for i, s in tree[1]]
        return verify_dual(model, fixed, yp, target)
    if kind == 'BRANCH':
        z = tree[1]
        assert z not in fixed
        ch = tree[2]
        c0 = ch[0] if 0 in ch else ch['0']
        c1 = ch[1] if 1 in ch else ch['1']
        lb0 = verify_tree(model, c0, {**fixed, z: 0}, target)
        lb1 = verify_tree(model, c1, {**fixed, z: 1}, target)
        return min(lb0, lb1)
    raise AssertionError(('bad tree node', kind))

def main(path='research/general-profiles/q7_small_lp_certs.json'):
    data = json.load(open(path))
    assert data['q'] == 7
    cases = data['cases']
    seen = set()
    for case in cases:
        n, p, lam, mu, op, kind, cert = case
        seen.add((n, tuple(p), lam, mu, bool(op)))
    expected = set()
    for n in (3, 4, 5):
        for p in profiles(n):
            for lam, mu, op in cell_list():
                expected.add((n, p, f"{lam.numerator}/{lam.denominator}",
                              f"{mu.numerator}/{mu.denominator}", op))
    assert seen == expected, ('coverage mismatch', len(seen), len(expected))
    assert len(cases) == len(expected) == 2880
    minlb = None
    ntree = nlp = 0
    t0 = time.time()
    for n, p, lam_s, mu_s, op_i, kind, cert in cases:
        p = tuple(p); lam = F(lam_s); mu = F(mu_s); op = bool(op_i)
        if kind == 'lp':
            m = build_model(p, lam, mu, op, False)
            yp = [(i, F(s)) for i, s in cert]
            lb = verify_dual(m, {}, yp, F(-1)); nlp += 1
        elif kind == 'tree':
            m = build_model(p, lam, mu, op, True)
            lb = verify_tree(m, cert, {}, F(-1)); ntree += 1
        else:
            raise AssertionError(('kind', kind))
        if minlb is None or lb < minlb[0]:
            minlb = (lb, n, p, lam, mu, op, kind)
    print('EXACT VERIFICATION PASSED:', len(cases), 'cases;',
          'lp', nlp, 'trees', ntree, '; min lower =', minlb,
          '; min(lower+1) =', minlb[0] + 1,
          '; time %.2fs' % (time.time() - t0))

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'research/general-profiles/q7_small_lp_certs.json')
