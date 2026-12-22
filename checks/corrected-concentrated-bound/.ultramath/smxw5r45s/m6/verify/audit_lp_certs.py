#!/usr/bin/env python3
"""Independent exact-rational audit of the q=6, q=7 LP/tree certificates.

Reconstructs every LP/relaxation directly from the mathematical model in
results/general-profiles.md (type capacities, sumset caps, condensed Macaulay
bands, optional binary-support big-M capacity constraints (C)), and verifies
weak duality exactly with fractions.Fraction.

This is a separate implementation from research/general-profiles/q*_lp_exact.py.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
import json, os, sys, time


def ffloor(x):
    return x.numerator // x.denominator


def fceil(x):
    return -((-x.numerator) // x.denominator)


def profiles(n, q):
    """Profiles p_1..p_{q-1} with sum n and p_1>=1."""
    def rec(parts_left, rem, cur):
        if parts_left == 1:
            if rem >= 0:
                yield tuple(cur + [rem])
            return
        for v in range(1 if not cur else 0, rem + 1):
            yield from rec(parts_left - 1, rem - v, cur + [v])
    # p1>=1
    for p1 in range(1, n + 1):
        def rest(k, rem, cur):
            if k == 1:
                yield tuple([p1] + cur + [rem])
                return
            for v in range(rem + 1):
                yield from rest(k - 1, rem - v, cur + [v])
        yield from rest(q - 3, n - p1, [])


def B(n, r):
    return comb(n + r - 2, r)


class Model:
    def __init__(self, keep_empty=False):
        self.keep_empty = keep_empty
        self.types = []      # (r, counts, cap, S, lo, hi)
        self.vars = []       # (ti, j)
        self.rows = []       # list of (dict idx->int/Fraction, rhs Fraction)
        self.c = []          # objective coeffs Fractions (length TOT)
        self.const = F(0)
        self.N = 0
        self.P = 0
        self.pairs = []
        self.bcounts = {}
        self.bv = {}
        self.strata = []

    def add_row(self, d, ub):
        dd = {}
        for k, v in d.items():
            if v != 0:
                dd[k] = F(v)
        if dd or self.keep_empty:
            self.rows.append((dd, F(ub)))

    def build_base(self, q, p, alpha, lam, mu=None, bound_mode='point', wmax=None):
        n = sum(p)
        Lp = sum((j - 1) * p[j - 1] for j in range(1, q - 1))
        bcounts = {1: p[0] - 1}
        for j in range(2, q - 1):
            bcounts[j] = p[j - 1] if j - 1 < len(p) else 0
        levels = [j for j in range(1, q - 1) if bcounts.get(j, 0) > 0]
        types = []
        for r in range(2, q + 1):
            for cl in combinations_with_replacement(levels, r):
                counts = {}
                for u in cl:
                    counts[u] = counts.get(u, 0) + 1
                cap = 1
                for u, k in counts.items():
                    cap *= comb(bcounts[u] + k - 1, k)
                if cap <= 0:
                    continue
                n1 = counts.get(1, 0)
                S = sum(cl)
                if bound_mode == 'q7small':
                    c1 = n1 + 1 - r
                    tmin = S + (ffloor(F(c1) * lam) if c1 >= 0 else ffloor(F(c1) * mu))
                    tmax = S + fceil(F(r) - F(r - 1) * lam) - 1
                else:
                    tmin = ffloor(F(S) + (n1 - r + 1) * alpha)
                    tmax = fceil(F(S + r) - (r - 1) * alpha) - 1
                lo = max(r, tmin, 2)
                hi = min(q, tmax)
                if lo <= hi:
                    types.append((r, dict(counts), cap, S, lo, hi))
        vars_ = []
        for ti, T in enumerate(types):
            for j in range(T[4], T[5] + 1):
                vars_.append((ti, j))
        N = len(vars_)
        Phi = -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))
        const = F(n * (n - 1) * (q - 1) - Phi) + lam * n - n * Lp
        c = [F(n * (q - j) - q if j <= q - 1 else -q) + lam for (ti, j) in vars_]
        self.types, self.vars, self.N, self.const, self.c = types, vars_, N, const, c
        self.TOT = N
        self.bcounts = bcounts
        self.q = q
        self.n = n
        # type capacity rows
        bytype = {}
        for i, (ti, j) in enumerate(vars_):
            bytype.setdefault(ti, []).append(i)
        for ti, T in enumerate(types):
            if self.keep_empty or ti in bytype:
                self.add_row({i: 1 for i in bytype[ti]}, T[2])
        # sumset caps
        byr = {}
        for i, (ti, j) in enumerate(vars_):
            byr.setdefault(types[ti][0], []).append(i)
        for r in range(2, q + 1):
            if self.keep_empty or r in byr:
                self.add_row({i: 1 for i in byr.get(r, [])}, B(n, r))
        # Macaulay bands
        pfull = [0] * (q + 1)
        for j in range(1, q - 1):
            pfull[j] = p[j - 1]

        def h1(w):
            return sum(pfull[j] for j in range(1, min(w, q - 1) + 1)) - 1

        def hrow(w, r):
            return {i: 1 for i, (ti, j) in enumerate(vars_)
                    if types[ti][0] == r and r <= j <= min(q, r + w - 1)}
        for w in range(1, (wmax if wmax is not None else q) + 1):
            H1 = h1(w)
            for r in range(2, q + 1):
                cur = hrow(w, r)
                if r == 2:
                    if self.keep_empty or cur:
                        self.add_row({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
                else:
                    prev = hrow(w, r - 1)
                    d = {}
                    for i, v in cur.items():
                        d[i] = d.get(i, 0) + r * v
                    for i, v in prev.items():
                        d[i] = d.get(i, 0) - (H1 + r - 1) * v
                    self.add_row(d, 0)

    def add_capacity_C(self, q, p):
        """Add binary support variables z_{r,j} and big-M constraints (C)."""
        n = self.n
        types, vars_, N = self.types, self.vars, self.N
        b = self.bcounts
        bv = {}
        for i, (ti, j) in enumerate(vars_):
            bv.setdefault((types[ti][0], j), []).append(i)
        pairs = [(r, j) for r in range(2, q + 1) for j in range(r, q + 1) if bv.get((r, j))]
        P = len(pairs)
        pid = {pr: k for k, pr in enumerate(pairs)}
        self.P = P
        self.pairs = pairs
        self.bv = bv
        self.c = self.c + [F(0)] * P
        TOT = N + P
        # beta <= B_r z
        for (r, j) in pairs:
            d = {i: 1 for i in bv[(r, j)]}
            d[N + pid[(r, j)]] = -B(n, r)
            self.add_row(d, 0)
        for k in range(P):
            self.add_row({N + k: 1}, 1)
        Mbig = sum(B(n, r) for r in range(2, q + 1)) + sum(b.values()) + 10
        strata = []
        for j in range(1, q - 1):
            if b.get(j, 0) > 0:
                strata.append((j, 1, None, b[j]))
        for (r, j) in pairs:
            strata.append((j, r, pid[(r, j)], None))
        self.strata = strata
        for ia, (u, r, pia, fixa) in enumerate(strata):
            for ib in range(ia, len(strata)):
                v, s, pib, fixb = strata[ib]
                t = r + s
                Bt = F(B(n, t))
                d = {}
                if t <= q:
                    for l in range(t, min(q, u + v - 2) + 1):
                        for i in bv.get((t, l), []):
                            d[i] = d.get(i, 0) + 1
                if r >= 2:
                    for i in bv[(r, u)]:
                        d[i] = d.get(i, 0) + 1
                if s >= 2:
                    for i in bv[(s, v)]:
                        d[i] = d.get(i, 0) + 1
                cb = F(fixa if r == 1 else 0) + F(fixb if s == 1 else 0)
                nz = 0
                if r >= 2:
                    d[N + pia] = d.get(N + pia, 0) + Mbig
                    nz += 1
                if s >= 2:
                    d[N + pib] = d.get(N + pib, 0) + Mbig
                    nz += 1
                self.add_row(d, Bt + 1 - cb + nz * Mbig)
        self.TOT = TOT


def check_dual(model, fixed, ypairs, target=None):
    """Exact weak-duality check with optional fixed support variables.

    fixed maps support index z (0..P-1) to 0 or 1.  ypairs is a list of
    (row_index, Fraction/substrate string) dual values, required <=0.
    Returns the certified lower bound const + dual objective.
    """
    N, TOT = model.N, model.TOT
    fixed_vars = {N + z: F(v) for z, v in fixed.items()}
    y_by_row = {}
    for ri, val in ypairs:
        if not (0 <= ri < len(model.rows)):
            raise AssertionError(('row index out of range', ri))
        y = val if isinstance(val, F) else F(val)
        if y > 0:
            raise AssertionError(('dual sign must be <=0', ri, y))
        y_by_row[ri] = y_by_row.get(ri, F(0)) + y
    # acc[k] = sum_i y_i A[i,k] for nonfixed columns
    acc = {}
    dualobj = F(0)
    for ri, y in y_by_row.items():
        if y == 0:
            continue
        row, ub = model.rows[ri]
        rhs = ub
        for k, v in row.items():
            if k in fixed_vars:
                rhs -= v * fixed_vars[k]
            else:
                acc[k] = acc.get(k, F(0)) + y * v
        dualobj += y * rhs
    # dual feasibility: A^T y <= c on all nonfixed columns
    for k in range(TOT):
        if k in fixed_vars:
            continue
        lhs = acc.get(k, F(0))
        ck = model.c[k]
        if lhs > ck:
            raise AssertionError(('dual infeasible at var', k, lhs, ck))
    lower = model.const + dualobj
    if target is not None and lower <= target:
        raise AssertionError(('bound not > target', str(lower), str(target)))
    return lower


def check_tree(model, tree, fixed=None, target=None):
    fixed = fixed or {}
    kind = tree[0]
    if kind == 'LEAF':
        yp = [(i, F(s)) for i, s in tree[1]]
        return check_dual(model, fixed, yp, target)
    if kind == 'BRANCH':
        z = int(tree[1])
        assert z not in fixed
        ch = tree[2]
        c0 = ch[0] if 0 in ch else ch['0']
        c1 = ch[1] if 1 in ch else ch['1']
        lb0 = check_tree(model, c0, {**fixed, z: 0}, target)
        lb1 = check_tree(model, c1, {**fixed, z: 1}, target)
        return min(lb0, lb1)
    raise AssertionError(('bad tree node', kind))


def cell_list(q):
    BPS = sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))
    out = []
    for i in range(len(BPS) - 1):
        out.append((BPS[i], BPS[i], False))
        out.append((BPS[i], BPS[i + 1], True))
    return out


def audit_q6(path):
    certs = json.load(open(path))
    q = 6
    cells = cell_list(q)
    expected = set()
    for n in range(2, q + 1):
        for p in profiles(n, q):
            for lam, mu, op in cells:
                expected.add((n, p, str(lam), True if op else False))
    seen = set()
    minmargin = None
    for cert in certs:
        n, p, typ = cert['n'], tuple(cert['p']), cert['typ']
        a, al = F(cert['a']), F(cert['al'])
        op = (typ == 'open')
        seen.add((n, p, str(a), op))
        m = Model(keep_empty=True)
        m.build_base(q, p, al, a)
        yp = [(i, F(num, den)) for i, num, den in cert['y']]
        # to avoid quadratic duplicate accumulation, target check exact
        lb = check_dual(m, {}, yp)
        assert lb == F(cert['lower_num'], cert['lower_den']), (n, p, a, lb)
        extra = F(cert['extra_n'], cert['extra_d'])
        margin = lb + extra + 1
        assert margin > 0
        if minmargin is None or margin < minmargin[0]:
            minmargin = (margin, n, p, typ, str(a), lb, extra)
    assert seen == expected, ('coverage mismatch q6', len(seen), len(expected))
    assert len(certs) == 2500
    print(f"q6 audit PASSED: {len(certs)} certificates; min(lower+extra+1)={minmargin}")


def audit_q7_n67(path):
    certs = json.load(open(path))
    q = 7
    cells = cell_list(q)
    expected = set()
    for n in (6, 7):
        for p in profiles(n, q):
            for lam, mu, op in cells:
                expected.add((n, p, str(lam), True if op else False))
    seen = set()
    minmargin = None
    for cert in certs:
        n, p, typ = cert['n'], tuple(cert['p']), cert['typ']
        a, al = F(cert['a']), F(cert['al'])
        op = (typ == 'open')
        seen.add((n, p, str(a), op))
        m = Model(keep_empty=True)
        m.build_base(q, p, al, a)
        yp = [(i, F(num, den)) for i, num, den in cert['y']]
        lb = check_dual(m, {}, yp)
        assert lb == F(cert['lower_num'], cert['lower_den']), (n, p, a, lb)
        extra = F(cert['extra_n'], cert['extra_d'])
        margin = lb + extra + 1
        assert margin > 0
        if minmargin is None or margin < minmargin[0]:
            minmargin = (margin, n, p, typ, str(a), lb, extra)
    assert seen == expected, ('coverage mismatch q7 n67', len(seen), len(expected))
    assert len(certs) == 8064
    print(f"q7 n=6,7 audit PASSED: {len(certs)} certificates; min(lower+extra+1)={minmargin}")


def audit_q7_small(path):
    data = json.load(open(path))
    assert data['q'] == 7 and data['nrange'] == [3, 4, 5]
    cases = data['cases']
    cells = cell_list(7)
    fs = lambda x: f"{x.numerator}/{x.denominator}"
    expected = set()
    for n in (3, 4, 5):
        for p in profiles(n, 7):
            for lam, mu, op in cells:
                expected.add((n, p, fs(lam), fs(mu), bool(op)))
    seen = set()
    minlb = None
    nlp = ntree = 0
    t0 = time.time()
    for case in cases:
        n, p, lam_s, mu_s, op_i, kind, cert = case
        p = tuple(p)
        lam, mu, op = F(lam_s), F(mu_s), bool(op_i)
        seen.add((n, p, lam_s, mu_s, op))
        m = Model()
        m.build_base(7, p, alpha=None, lam=lam, mu=mu, bound_mode='q7small', wmax=6)
        extra = F(1) if (op and lam == 0) else (F(1, lam.denominator) if op else F(0))
        m.const += extra
        if kind == 'lp':
            m.add_capacity_C(7, p)
            yp = [(i, F(s)) for i, s in cert]
            lb = check_dual(m, {}, yp, F(-1))
            nlp += 1
        elif kind == 'tree':
            m.add_capacity_C(7, p)
            lb = check_tree(m, cert, {}, F(-1))
            ntree += 1
        else:
            raise AssertionError(('unknown kind', kind))
        if minlb is None or lb < minlb[0]:
            minlb = (lb, n, p, lam, mu, op, kind)
    assert seen == expected, ('coverage mismatch q7 small', len(seen), len(expected))
    assert len(cases) == 2880
    assert minlb[0] > F(-1), minlb
    print(f"q7 n=3,4,5 audit PASSED: {len(cases)} cases; lp={nlp} trees={ntree}; "
          f"min lower = {minlb[0]} at n={minlb[1]} p={minlb[2]} lam={minlb[3]} mu={minlb[4]} "
          f"open={minlb[5]} kind={minlb[6]}; time {time.time()-t0:.2f}s")


if __name__ == '__main__':
    root = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..'))
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', 'q6'):
        audit_q6(os.path.join(root, 'research/general-profiles/q6_lp_certs.json'))
    if which in ('all', 'q7n67'):
        audit_q7_n67(os.path.join(root, 'research/general-profiles/q7_n67_lp_certs.json'))
    if which in ('all', 'q7small'):
        audit_q7_small(os.path.join(root, 'research/general-profiles/q7_small_lp_certs.json'))
