#!/usr/bin/env python3
"""Coordinator's independent exact audit of m3's truncation-defect proof and
support-{1,2} boundary certificates (q=11,12, n=q-1,q).

Own implementation from the definitions; exact integers/Fractions only.
"""
import sys, os, json, gzip
from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement

def ffloor(x):
    x = F(x); return x.numerator // x.denominator
def fceil(x):
    x = F(x); return -((-x.numerator) // x.denominator)
def Phi(q, n): return n*n - comb(n+q-2, q-1)
def Bfun(q, n):
    return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))
def Kfun(q, n):
    return n*(n-1)*(q-1) + comb(n+q-2, q-1) - n*n
def Delta(q, n): return Phi(q, n) - Bfun(q, n)
def Fval(q, n, k):
    return q*comb(n+k-2, k) - (n-1)*comb(n+k-2, k-1) - comb(n+q-3, q-1)

def farey(q):
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b+1)))
def cells_of(q):
    pts = farey(q); out = []
    for i in range(len(pts)-1):
        out.append((pts[i], pts[i], False))
        out.append((pts[i], pts[i+1], True))
    return out

def build_model(p, lam, mu, op, q):
    """Independent cell model, type order by combinations_with_replacement."""
    p = tuple(p); n = sum(p); lam = F(lam); mu = F(mu)
    assert len(p) == q-1 and p[0] >= 1 and p[-1] == 0
    Lp = sum((j-1)*p[j-1] for j in range(1, q))
    bu = {}
    for u in range(1, q):
        val = p[u-1] - (1 if u == 1 else 0)
        if val > 0: bu[u] = val
    levels = sorted(bu)
    types = []
    for r in range(2, q+1):
        for cu in combinations_with_replacement(levels, r):
            cnt = {}
            for u in cu: cnt[u] = cnt.get(u, 0) + 1
            cap = 1
            for u, k in cnt.items(): cap *= comb(bu[u] + k - 1, k)
            S = sum(cu); n1 = cnt.get(1, 0); c1 = n1 + 1 - r
            tmin = S + (ffloor(c1*lam) if c1 >= 0 else ffloor(c1*mu))
            tmax = S + fceil(F(r) - F(r-1)*lam) - 1
            lo = max(r, tmin, 2); hi = min(q, tmax)
            if lo <= hi: types.append((r, cap, lo, hi))
    variables = []
    for ti, (r, cap, lo, hi) in enumerate(types):
        for j in range(lo, hi+1): variables.append((ti, j))
    N = len(variables)
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if op else F(0)
    const = F(Kfun(q, n)) - n*Lp + lam*n + extra
    cvec = [F(n*(q-j) - q) + lam for (ti, j) in variables]
    rows = []
    def addrow(d, ub):
        dd = {i: F(v) for i, v in d.items() if v != 0}
        if dd: rows.append((dd, F(ub)))
    bytype = {}
    for i, (ti, j) in enumerate(variables): bytype.setdefault(ti, []).append(i)
    for ti, (r, cap, lo, hi) in enumerate(types):
        if ti in bytype: addrow({i: 1 for i in bytype[ti]}, cap)
    byr = {}
    for i, (ti, j) in enumerate(variables): byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, q+1):
        if r in byr: addrow({i: 1 for i in byr[r]}, comb(n+r-2, r))
    for w in range(1, q+1):
        H1 = sum(p[j-1] for j in range(1, min(w, q-1)+1)) - 1
        band = {}
        for r in range(2, q+1):
            band[r] = {i: 1 for i, (ti, j) in enumerate(variables)
                       if types[ti][0] == r and r <= j <= min(q, r+w-1)}
        for r in range(2, q+1):
            cur = band[r]
            if r == 2:
                if cur: addrow({i: 2*v for i, v in cur.items()}, (H1+1)*H1)
            else:
                prev = band[r-1]; e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r*v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1+r-1)*v
                addrow(e, 0)
    return dict(const=const, c=cvec, rows=rows, N=N)

def verify_dual(model, y):
    rows = model['rows']; acc = {}; dobj = F(0); seen = set()
    for ri, num, den in y:
        assert 0 <= ri < len(rows) and ri not in seen and den > 0
        seen.add(ri); yi = F(num, den); assert yi <= 0
        d, ub = rows[ri]; dobj += yi*ub
        for k, a in d.items(): acc[k] = acc.get(k, F(0)) + yi*a
    for k, v in acc.items():
        assert k < model['N'] and v <= model['c'][k], ('infeasible', k)
    return model['const'] + dobj

def main():
    print('=== 1. Analytic Boolean / truncation-defect checks ===')
    checks = []
    for q in (11, 12):
        for n in range(7, q+1):
            slack = Delta(q, n) - Delta(q-1, n)
            vals = [Fval(q, n, k) for k in range(1, q+1)]
            mx = max(vals)
            # no-B-row bound: C>=n => F <= -(n-1)n - C(n+q-3,q-1)
            nobound = -(n-1)*n - comb(n+q-3, q-1)
            print('q=%d n=%d Slack=%d max_kF=%d noBrow<=%d' % (q, n, slack, mx, nobound))
            if n <= q-2:
                assert mx == slack and mx > 0 > nobound
                checks.append(('boolean', q, n))
            else:
                Fq2 = Fval(q, n, q-2); Fq1 = Fval(q, n, q-1)
                assert Fq2 > 0 and Fq1 == 0
                others = [Fval(q, n, k) for k in range(1, q+1) if k not in (q-2, q-1)] + [nobound]
                Mneg = max(others)
                assert Mneg < 0
                rho_req = F(slack - Mneg, Fq2 - Mneg)
                rho0 = F(n-2, n+q-4)
                bvals = []
                for b3 in range(1, n):
                    b12 = n-1-b3; r = q-2
                    inc = comb(b12+r-1, r) + b3*comb(b12+r-2, r-1)
                    bvals.append(F(inc, comb(n+r-2, r)))
                maxrho = max(bvals)
                bound0 = Mneg*(1-rho0) + Fq2*rho0
                bound1 = Mneg*(1-maxrho) + Fq2*maxrho
                print('  Mneg=%d F=%d rho_req=%s rho0=%s maxrho=%s (at b3=%d)' % (
                    Mneg, Fq2, rho_req, rho0, maxrho, bvals.index(maxrho)+1))
                print('  bound0=%s <= Slack %s ; bound1=%s <= Slack %s' % (
                    bound0, bound0 <= slack, bound1, bound1 <= slack))
                assert rho0 < rho_req and maxrho < rho_req
                assert bound0 <= slack and bound1 <= slack
                checks.append(('refined', q, n))
    print('analytic checks passed:', checks)

    print('=== 2. Profile partition counts at n=q-1,q ===')
    for q in (11, 12):
        for n in (q-1, q):
            total = comb(n+q-4, q-3)
            # P3<n: sum over p1+p2+p3<=n-1, p1>=1, rest arbitrary? count via profiles
            # profiles are compositions p1..p_{q-2}, p1>=1, sum n.
            # P3 := p1+p2+p3 (p_j=0 for j>q-2; note p_{q-1}=0).
            cnt_P3lt = 0; cnt_P3eq_p3pos = 0; cnt_supp12_p2pos = 0; cnt_conc = 0
            # enumerate recursively efficiently
            def rec(level, rem, first3):
                nonlocal cnt_P3lt, cnt_P3eq_p3pos, cnt_supp12_p2pos, cnt_conc
                if level == q-2:
                    p3sum = first3
                    if p3sum < n:
                        cnt_P3lt += 1
                    else:
                        # p1+p2+p3=n, p3>=1 (since p1>=1 and p2>=0; p3=0 with p1+p2=n impossible? p1+p2<=n; if p3=0 then p1+p2=n and p_j=0 j>=3 => support12)
                        # check p3
                        pass
                    return
                for v in range(rem+1 if level>1 else rem):
                    pass
            # direct loops for first 3, then composition of rest
            # p1 from1..n, p2 0..n-p1, p3 0..n-p1-p2; rest q-5? profiles length q-2 => p1..p_{q-2}; after p3 there are q-5 levels (4..q-2)
            rest_levels = q-5
            for p1 in range(1, n+1):
                for p2 in range(0, n-p1+1):
                    for p3 in range(0, n-p1-p2+1):
                        s3 = p1+p2+p3
                        if s3 > n: continue
                        rem = n - s3
                        # number compositions of rem into rest_levels nonneg parts
                        ways = comb(rem + rest_levels - 1, rest_levels - 1) if rest_levels > 0 else (1 if rem == 0 else 0)
                        if s3 < n:
                            cnt_P3lt += ways
                        else:  # s3 == n, rem=0
                            if p3 >= 1:
                                cnt_P3eq_p3pos += 1
                            elif p2 >= 1:
                                cnt_supp12_p2pos += 1
                            else:
                                cnt_conc += 1
            print('q=%d n=%d total=%d P3<n=%d P3=n,p3>=1=%d supp12,p2>=1=%d concentrated=%d sum=%d' % (
                q, n, total, cnt_P3lt, cnt_P3eq_p3pos, cnt_supp12_p2pos, cnt_conc,
                cnt_P3lt + cnt_P3eq_p3pos + cnt_supp12_p2pos + cnt_conc))
            assert cnt_P3lt + cnt_P3eq_p3pos + cnt_supp12_p2pos + cnt_conc == total
    print('=== 3. Audit of m3 support-{1,2} boundary certificates ===')
    fn = '.ultramath/smxwy35aq/m3/certs_support12_boundary.jsonl.gz'
    recs = [json.loads(l) for l in gzip.open(fn, 'rt') if l.strip()]
    seen = set(); bad = 0; stats = {}
    for rec in recs:
        q = rec['q']; n = rec['n']; p = tuple(rec['p'])
        lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
        model = build_model(p, lam, mu, op, q)
        lb = verify_dual(model, rec['y'])
        lbB = lb + Phi(q, n) - Bfun(q, n)
        if not lbB > -1: bad += 1
        key = (q, n, p, str(lam), str(mu), op)
        assert key not in seen, ('dup', key)
        seen.add(key)
        st = stats.setdefault((q, n), [0, None])
        st[0] += 1
        if st[1] is None or lbB < st[1][0]: st[1] = (lbB, p, str(lam), str(mu), op)
    expected = set()
    for q in (11, 12):
        for n in (q-1, q):
            for p2 in range(1, n):
                p = tuple([n-p2, p2] + [0]*(q-3))
                for lam, mu, op in cells_of(q):
                    expected.add((q, n, p, str(lam), str(mu), op))
    print('records=%d expected=%d bad=%d missing=%d extra=%d' % (
        len(recs), len(expected), bad, len(expected-seen), len(seen-expected)))
    for (q, n), (cnt, mn) in sorted(stats.items()):
        print('  q=%d n=%d cases=%d minLB=%s' % (q, n, cnt, mn[0]))
    assert bad == 0 and seen == expected
    print('COORDINATOR INDEPENDENT AUDIT PASSED')

if __name__ == '__main__':
    main()
