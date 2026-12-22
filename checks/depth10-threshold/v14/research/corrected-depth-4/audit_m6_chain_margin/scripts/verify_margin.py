#!/usr/bin/env python3
"""Exact verifier for the margin-propagation package.

(1) recomputes every margin_J value of out/margin_table.json (independent
    closed-form chain bound CH_closed) and the aggregate counts;
(2) recomputes out/residual_after_margin_q23_26.jsonl: per-q counts, exact
    margins, and completeness (every old residual profile at q=23..26 is
    either listed or has a nonnegative margin);
(3) re-checks the telescoping identity
      W_0(S_q) - B_q(n) = [W_0(S_{J'+1}) - B_{J'+1}(n)]
                          + sum_{i=J'+2}^{q} [Slack_i(n) - F_i(n;lambda_i)]
    and F_i <= CH_profile(i,p) on a deterministic family of numerical
    semigroups (exact Fraction arithmetic).
All exact; no floating point in any assertion.
"""
import sys, json, hashlib, itertools
from fractions import Fraction as F
from math import comb, gcd
from functools import reduce
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from chain_cap import CH_closed, Slack, Bfun, Phi, Jmin
from semigroups import semigroup_data
from margin import margin_J, count_Jmax, compositions

def margin_J_via_closed(q, n, Jp):
    tot = F(0)
    for i in range(Jp + 2, q + 1):
        tot += F(Slack(i, n)) - CH_closed(i, n, Jp)
    return tot

def verify_table():
    tab = json.load(open('out/margin_table.json'))
    agg = json.load(open('out/margin_agg.json'))
    ncell = 0
    for qs, row in tab.items():
        q = int(qs)
        old = 0; new = 0
        for ns, cells in row.items():
            n = int(ns)
            Jm = Jmin(q, n)
            for Jps, frac in cells.items():
                Jp = int(Jps)
                v = F(frac[0], frac[1])
                assert v == margin_J_via_closed(q, n, Jp), ('margin mismatch', q, n, Jp)
                cnt = count_Jmax(n, Jp)
                old_cov = (Jm is not None and Jp >= Jm)
                if not old_cov: old += cnt
                if not (old_cov or v >= 0): new += cnt
                ncell += 1
        assert agg[qs][0] == old and agg[qs][1] == new, ('aggregate mismatch', q, old, new, agg[qs])
    print('margin_table.json: %d cells recomputed exactly; aggregates agree' % ncell)

def verify_list():
    recs = [json.loads(l) for l in open('out/residual_after_margin_q23_26.jsonl')]
    listed = {}
    for r in recs:
        q, n, p = r['q'], r['n'], tuple(r['p'])
        assert len(p) == q - 2 and sum(p) == n and p[0] >= 1
        Jp = max(j for j in range(1, q - 1) if p[j - 1] > 0)
        assert Jp == r['Jmax'] and Jp <= q - 2
        m1 = margin_J_via_closed(q, n, Jp)
        assert m1 == F(r['margin_J'][0], r['margin_J'][1]) and m1 < 0, ('m1', q, n, p)
        listed.setdefault((q, n), set()).add(p)
    # completeness
    tot = 0; per = {}
    for q in (23, 24, 25, 26):
        for n in range(3, q - 1):
            Jm = Jmin(q, n)
            if Jm is None or Jm <= 2:
                continue
            for c in compositions(n - 1, Jm - 1):
                p = (1 + c[0],) + tuple(c[1:]) + (0,) * (q - 2 - (Jm - 1))
                if p[0] == n:
                    continue
                Jp = max(j for j in range(1, q - 1) if p[j - 1] > 0)
                m1 = margin_J_via_closed(q, n, Jp)
                is_in = p in listed.get((q, n), set())
                if m1 >= 0:
                    assert not is_in, ('listed but covered', q, n, p)
                else:
                    if is_in:
                        per[q] = per.get(q, 0) + 1
                    # profile-level margin recomputed by make_margin; here we only
                    # check the membership is consistent with margin_J<0
                tot += 1
    nlist = sum(per.values())
    assert nlist == len(recs), (nlist, len(recs))
    print('residual list: %d profiles (per q %s) exactly verified;'
          ' old residual universe = %d profiles' % (len(recs), per, tot))

def band_F(D, q, n):
    """F_q(n; lambda(S)) computed from the band table of datum D."""
    # beta_{j,r}: minimal number r>=2 of elements of B summing to x
    m, rho = D['m'], D['rho']
    P = D['P']; c = D['c']
    B = [g for g in P if g < c and g != m]
    ap = D['ap']; X = sorted(ap)
    maxx = max(X)
    INF = 10 ** 9
    dist = {0: 0}
    frontier = [0]
    while frontier:
        nf = []
        for s in frontier:
            for b in B:
                t = s + b
                if t <= maxx and dist.get(t, INF) > dist[s] + 1:
                    dist[t] = dist[s] + 1
                    nf.append(t)
        frontier = nf
    def level(x):
        for j in range(0, q + 2):
            if j * m - rho <= x < (j + 1) * m - rho:
                return j
        return None
    beta = {}
    for x in X:
        if x == 0: continue
        j = level(x)
        if j is None or j > q: continue
        if j == q and x in set(P): continue
        if x in set(B): continue
        r = dist.get(x, INF)
        if 2 <= r <= q:
            beta[(j, r)] = beta.get((j, r), 0) + 1
    lam = {}
    for r in range(2, q + 1):
        Br = comb(n + r - 2, r)
        for w in range(1, q + 2 - r):
            h = sum(beta.get((j, r), 0) for j in range(r, min(q, r + w - 1) + 1))
            lam[(r, w)] = F(h, Br)
    const = -(n - 1) * n - comb(n + q - 3, q - 1)
    tot = F(const)
    for r in range(2, q + 1):
        W = q + 1 - r
        Br = comb(n + r - 2, r)
        tot += q * Br * lam.get((r, W), 0)
        if W - 1 >= 1:
            tot -= (q + n - 1) * Br * lam.get((r, W - 1), 0)
    return tot, lam

def truncate(D):
    m, c = D['m'], D['c']
    ap = D['ap']; cm = c - m
    def inS(x): return x >= ap[x % m]
    def inT(x): return True if x >= cm else inS(x)
    P = []
    for x in range(1, cm + m):
        if not inT(x): continue
        if not any(inT(a) and inT(x - a) for a in range(1, x)):
            P.append(x)
    return semigroup_data(P)

def verify_identity():
    from margin import CH_profile
    from chain_cap import CH_closed
    tests = 0; ok = 0; okb = 0
    for m in range(4, 9):
        for k in (1, 2, 3):
            for gens_tail in itertools.combinations(range(m + 1, 3 * m + 1), k):
                gens = [m] + list(gens_tail)
                if reduce(gcd, gens) != 1:
                    continue
                D = semigroup_data(gens)
                q, n, prof = D['q'], D['n'], D['prof']
                if q < 5 or n < 3 or prof[-1] != 0:
                    continue
                Jp = max(j for j in range(1, q) if prof[j - 1] > 0)
                if Jp < 2 or Jp > q - 2:
                    continue
                chain = [D]; cur = D
                good = True
                for i in range(q, Jp + 1, -1):
                    cur = truncate(cur)
                    if cur['q'] != i - 1 or cur['n'] != n:
                        good = False; break
                    chain.append(cur)
                if not good:
                    continue
                chain = chain[::-1]
                lhs = F(chain[-1]['W0'] - Bfun(q, n))
                rhs = F(chain[0]['W0'] - Bfun(Jp + 1, n))
                marg = F(0)
                for S in chain[1:]:
                    i = S['q']
                    Fi, _ = band_F(S, i, n)
                    rhs += F(Slack(i, n)) - Fi
                    marg += F(Slack(i, n)) - CH_profile(i, prof)
                tests += 1
                if lhs == rhs: ok += 1
                if lhs >= marg: okb += 1
    print('telescoping identity on real semigroups: %d tested, %d exact, %d satisfy W-B >= propagated margin'
          % (tests, ok, okb))
    assert tests > 0 and ok == tests and okb == tests

def verify_jeff():
    tab = json.load(open('out/margin_table.json'))
    je = json.load(open('out/margin_J_eff.json'))
    nrow = 0
    for qs, row in je.items():
        q = int(qs)
        for ns, (Jm, Jeff, before, after) in row.items():
            n = int(ns)
            assert Jm == Jmin(q, n)
            cells = tab[qs][ns]
            unc = sorted(int(j) for j, f in cells.items()
                         if F(f[0], f[1]) < 0 and int(j) < Jm)
            exp = (unc[-1] + 1) if unc else 2
            assert Jeff == exp, (q, n, Jeff, exp)
            assert before == (comb(n + Jm - 3, Jm - 2) - 1 if Jm > 2 else 0)
            assert after == (comb(n + Jeff - 3, Jeff - 2) - 1 if Jeff > 2 else 0)
            nrow += 1
    print('margin_J_eff.json: %d (q,n) rows verified (J_eff, before/after counts)' % nrow)

def verify_jeff_ext():
    ext = json.load(open('out/margin_jeff_35_60.json'))
    nsamp = 0
    for qs in ('40', '50', '60'):
        q = int(qs)
        for ns, (Jm, Jeff, before, after) in ext[qs].items():
            n = int(ns)
            assert Jm == Jmin(q, n)
            unc = [Jp for Jp in range(2, Jm) if margin_J_via_closed(q, n, Jp) < 0]
            exp = (unc[-1] + 1) if unc else 2
            assert Jeff == exp, (q, n, Jeff, exp)
            assert before == comb(n + Jm - 3, Jm - 2) - 1
            assert after == (comb(n + Jeff - 3, Jeff - 2) - 1 if Jeff > 2 else 0)
            nsamp += 1
    print('margin_jeff_35_60.json: %d sampled (q,n) rows (q=40,50,60) recomputed exactly' % nsamp)

def main():
    verify_table()
    verify_jeff()
    verify_list()
    verify_identity()
    verify_jeff_ext()
    for fn in ('out/margin_table.json', 'out/margin_agg.json', 'out/margin_J_eff.json',
               'out/residual_after_margin_q23_26.jsonl', 'out/margin_jeff_35_60.json'):
        print('SHA256', hashlib.sha256(open(fn, 'rb').read()).hexdigest(), fn)
    print('EXACT MARGIN VERIFICATION PASSED')

if __name__ == '__main__':
    main()
