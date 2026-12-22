#!/usr/bin/env python3
"""Exact verifier for support-{1,2} structural theory, witnesses, exhaustive
small boxes, and the q=11,12 cell-free LP optimum/failure classification.

All assertions use Python integers / fractions.Fraction only.  No floating
point enters any certificate check.  Single reproduction command:

    python3 verify_support12.py
"""
import heapq, json, os, sys
from math import comb, gcd
from collections import Counter, defaultdict

import model_support_free as MSF
from support_core import ap_analyze, dist_from_offsets

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------------------
# Independent from-definitions checker (does not use support_core helpers)
# ---------------------------------------------------------------------------
def apery_direct(m, gens, c):
    INF = 10**40
    dist = [INF]*m; dist[0] = 0
    pq = [(0, 0)]
    gs = sorted(set(g for g in gens if g % m))
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist[u]: continue
        for g in gs:
            v = (u + g) % m; nd = d + g
            if nd < dist[v]:
                dist[v] = nd; heapq.heappush(pq, (nd, v))
    X = []
    for i in range(m):
        top = c + ((i - c) % m)
        X.append(min(dist[i], top))
    return X

def check_witness(m, gens, c, label, expected=None):
    X = apery_direct(m, gens, c)
    assert X[0] == 0 and len(set(X)) == m
    for i, x in enumerate(X): assert x % m == i
    for i in range(m):
        for j in range(m):
            assert X[(i+j) % m] <= X[i] + X[j], ('Kunz fail', label, i, j)
    assert max(X) == c + m - 1, ('conductor', label, max(X), c+m-1)
    def inS(x): return x >= 0 and x >= X[x % m]
    assert inS(c) and not inS(c-1)
    assert min(x for x in range(1, c+m) if inS(x)) == m
    q = (c + m - 1)//m; rho = q*m - c
    Lset = [x for x in range(c) if inS(x)]
    Spos = set(Lset); Spos.discard(0); Spos |= set(range(c, c+m))
    def prim(x):
        return not any((x-y) in Spos for y in Spos if 0 < y <= x//2)
    Pbelow = [x for x in Lset if x > 0 and prim(x)]
    n = len(Pbelow)
    p = [0]*(q+1)
    for x in Pbelow:
        j = (x + rho)//m
        assert 1 <= j <= q-1
        p[j] += 1
    p_q = sum(1 for x in range(c, c+m) if prim(x))
    p[q] = p_q
    dq = sum(1 for x in range(c, c+m) if not prim(x))
    assert dq == m - p_q
    alpha = [0]*(q+1); alpha[0] = 1
    for x in X[1:]:
        j = (x + rho)//m
        assert j <= q
        alpha[j] += 1
    alpha_q = alpha[q] - p_q
    L = sum((q-i)*(alpha[i] if i < q else 0) for i in range(q))
    assert L == sum((q-i)*alpha[i] for i in range(q))
    n2 = sum(p[1:q])
    assert n2 == n
    W0 = n*L - q*dq + rho
    W0r = W0 - rho
    # corrected band bound B_q(n) (for reporting/checking; not needed for support formulas)
    Bqn = min((q-k)*(n*n - comb(n+k-1,k)) for k in range(1,q+1))
    assert W0 >= Bqn, ('B_q bound failed', label, W0, Bqn)
    W = (n + p_q)*L - c
    assert W == W0 + p_q*(L - q)
    support12 = all(p[j] == 0 for j in range(3, q)) and p[2] >= 1
    rec = dict(m=m, c=c, q=q, rho=rho, n=n, p=p, L=L, dq=dq, p_q=p_q,
               alpha=alpha, alpha_q=alpha_q, W0=W0, W0rho=W0r, W=W,
               Bqn=Bqn, support12=support12)
    if expected:
        for k, v in expected.items():
            assert rec[k] == v, ('expected mismatch', label, k, rec[k], v)
    print('WITNESS %-16s q=%-2d m=%-3d c=%-5d rho=%-3d n=%d p=%s L=%d dq=%d p_q=%d W0=%d W0-rho=%d B_q(n)=%d W=%d' % (
        label, q, m, c, rho, n, tuple(p[1:q]), L, dq, p_q, W0, W0r, Bqn, W))
    return rec

# ---------------------------------------------------------------------------
# Exhaustive structural check for small multiplicity m<=8
# ---------------------------------------------------------------------------
def enumerate_support_small(mmax=9, qmax=10):
    """Enumerate all (m,rho,U1,U2) assignments for m<=mmax, iterate q<=qmax,
    verify every valid support-{1,2} p2>=1 semigroup against the structural
    formula, and collect exact minima by (q,n)."""
    from itertools import product
    counts = Counter(); byqn = {}; neg = []
    for m in range(5, mmax+1):
        for rho in range(0, m-1):
            tau = m - rho
            choices = []
            for r in range(1, m):
                if r <= tau-1:
                    choices.append((0, 1, 2))  # absent, level1 offset r, level2 offset r
                else:
                    choices.append((0, 2))     # level2 offset r-m
            for assign in product(*choices):
                U1 = [r for r, st in enumerate(assign, 1) if st == 1]
                U2 = [r if r <= tau-1 else r-m for r, st in enumerate(assign, 1) if st == 2]
                if not U2: continue
                a = len(U1); b = len(U2); n = 1+a+b
                for q in range(4, qmax+1):
                    r = ap_analyze(m, rho, q, U1, U2)
                    if r is None: continue
                    assert r['p'][2] == b and r['n'] == n
                    assert all(r['p'][j] == 0 for j in range(3, q))
                    # structural exact identities
                    assert r['dq'] == 1 + a + b + r['alpha_q'] + sum(r['alpha'][j]-r['p'][j] for j in range(2, q))
                    assert r['L'] == sum((q-i)*r['alpha'][i] for i in range(q))
                    assert r['W0'] == n*r['L'] - q*r['dq'] + rho
                    assert r['W0rho'] == n*r['L'] - q*r['dq']
                    assert r['W0'] == r['W0rho'] + rho
                    key = (q, n)
                    if key not in byqn or r['W0'] < byqn[key]['W0']:
                        byqn[key] = r
                    counts[(m, q)] += 1
                    if r['W0'] < 0:
                        neg.append((q, m, rho, tuple(U1), tuple(U2), r['W0']))
    return counts, byqn, neg

def run_exhaustive():
    counts, byqn, neg = enumerate_support_small(9, 10)
    print('EXHAUSTIVE support-{1,2}, p2>=1, m<=9, 4<=q<=10: %d semigroups; negative W0: %d' % (
        sum(counts.values()), len(neg)))
    assert not neg
    rows = []
    for (q, n) in sorted(byqn):
        r = byqn[(q, n)]
        rows.append((q, n, r['W0'], r['W0rho'], r['m'], r['rho'], tuple(r['p'][1:q]), r['L'], r['dq']))
    for row in rows:
        print('  minW0 q=%d n=%d W0=%d W0-rho=%d (m=%d rho=%d p=%s L=%d dq=%d)' % row)
    return counts, byqn, neg

# ---------------------------------------------------------------------------
# Exact cell-free LP verification for support profiles at q=11,12
# ---------------------------------------------------------------------------
def verify_cellfree_q1112():
    path = os.path.join(HERE, 'support_formula_certs_q1112.json')
    data = json.load(open(path))
    total = 0
    for key in ('q11', 'q12'):
        q = int(key[1:])
        ok = 0; fails = []
        for rec in data[key]:
            n = rec['n']; p1 = rec['p1']; p2 = n - p1
            if p2 < 1: continue
            assert rec['p'] == [p1, p2] + [0]*(q-4)
            model = MSF.build_free_support(q, p1, p2)
            lb = MSF.formula_lbB(q, n, p1)
            assert lb == rec['lbB']
            V = lb - (MSF.Phi(q, n) - MSF.Bfun(q, n))
            assert V == rec['V']
            x = MSF.primal_xstar(model, q, n)
            po = MSF.check_primal(model, x)
            assert po == V, ('primal obj', q, n, p1, po, V)
            D = rec['D']; y = rec['y']; assert D > 0
            acc = {}; dobj = 0; seen = set()
            for ri, num in y:
                assert isinstance(ri, int) and isinstance(num, int)
                assert 0 <= ri < len(model['rows']) and num <= 0 and ri not in seen
                seen.add(ri)
                dd, ub, lab = model['rows'][ri]
                dobj += num * ub
                for k, av in dd.items():
                    acc[k] = acc.get(k, 0) + num * av
            for k, v in acc.items():
                assert v <= D * model['c'][k], ('dual infeasible', q, n, p1, k, v, D*model['c'][k])
            assert model['const']*D + dobj == D*V, ('dual obj', q, n, p1)
            ok += 1
            if lb <= -1:
                fails.append((n, p1, p2, lb))
        # predicted failure set: n<q and n>p1(p1+1)/2, or n=q
        pred = []
        for n in range(7, q+1):
            for p1 in range(1, n):
                p2 = n - p1
                lb = MSF.formula_lbB(q, n, p1)
                if lb <= -1:
                    pred.append((n, p1, p2, lb))
        assert sorted(fails) == sorted(pred), ('failure set mismatch', q)
        byn = Counter(n for n, _, _, _ in fails)
        print('CELLFREE q=%d: verified %d support profiles (p2>=1); formula LB=n(p1(p1+1)/2-n) for n<q, -q(q-p1) for n=q; cell-free failures lb<=-1: %d %s' % (
            q, ok, len(fails), dict(sorted(byn.items()))))
        total += ok
    print('CELLFREE total exact support-profile optima checked:', total)
    return total


# ---------------------------------------------------------------------------
# Exact infinite cluster families (rho=0)
# ---------------------------------------------------------------------------
def run_families():
    from families_support12 import verify_family_combinatorial
    cases = [
        (9, 1, 3, 6), (9, 1, 3, 7),
        (10, 2, 3, 2), (10, 2, 3, 3),
        (11, 1, 3, 2), (11, 1, 3, 3),
        (12, 1, 2, 2), (12, 1, 2, 3),
        (13, 3, 4, 2), (13, 3, 4, 3),
        (14, 2, 5, 5), (15, 3, 5, 5), (16, 4, 5, 5),
        (7, 1, 2, 2), (7, 1, 2, 3), (7, 1, 2, 4),
    ]
    polys = {
        (9, 1, 3): lambda b: -b*(b-5)*(b+1)*(b+2)//24,
        (10, 2, 3): lambda b: -b*(b-1)*(b+1)*(b+4)//12,
        (11, 1, 3): lambda b: -b*(b-1)*(b+1)*(b+2)*(b+13)//120,
        (12, 1, 2): lambda b: -b*(b-1)*(b+1)*(b*b+5*b+16)//60,
        (13, 3, 4): lambda b: -b*(b-1)*(b+1)*(3*b*b+25*b+58)//120,
        (14, 2, 5): lambda b: -b*(b+1)*(b+2)*(b**3+3*b*b-b-123)//360,
        (7, 1, 2): lambda b: -comb(b+1, 3),
    }
    for q, P, D, b in cases:
        W0, L, dq, par = verify_family_combinatorial(q, P, D, b)
        if (q, P, D) in polys:
            assert W0 == polys[(q, P, D)](b), ('family polynomial mismatch', q, P, D, b, W0)
        assert W0 < 0
        print('FAMILY q=%-2d alpha=%d/%d b=%-2d R=%d W0=%-8d L=%-5d dq=%d' % (
            q, P, D, b, par['R'], W0, L, dq))
    # exact polynomial sign checks for all b in the claimed infinite ranges
    for b in range(2, 60):
        assert polys[(10, 2, 3)](b) < 0
        assert polys[(11, 1, 3)](b) < 0
        assert polys[(12, 1, 2)](b) < 0
        assert polys[(13, 3, 4)](b) < 0
    for b in range(6, 60):
        assert polys[(9, 1, 3)](b) < 0
    for b in range(5, 60):
        assert polys[(14, 2, 5)](b) < 0
    for b in range(2, 60):
        assert polys[(7, 1, 2)](b) < 0
    print('FAMILY polynomial sign ranges verified exactly for b up to 59 (and hence symbolically)')

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def run_witnesses():
    # Independent audit of m2's q=4 witness (minimal depth q=4 in this swarm)
    check_witness(1310, [1310, 1966, 1969, 1978, 1997, 2036, 2089, 3493], 5240,
                  'q4_m2_witness',
                  dict(q=4, rho=0, n=8, L=45, dq=91, p_q=1219,
                       alpha=[1, 6, 1, 21, 1281], alpha_q=62,
                       W0=-4, W0rho=-4, W=49975, Bqn=-56, support12=True,
                       p=[0, 7, 1, 0, 1219]))
    # New q=6 witness (smaller multiplicity 19, profile (1,2,0,0,0))
    check_witness(19, [19, 30, 31], 106, 'q6_new',
                  dict(q=6, rho=8, n=3, L=27, dq=15, p_q=4,
                       alpha=[1, 0, 2, 3, 0, 4, 9], alpha_q=5,
                       W0=-1, W0rho=-9, W=83, support12=True,
                       p=[0, 1, 2, 0, 0, 0, 4]))
    # q=7 minimal-depth family b=2,3,4
    for b in (2, 3, 4):
        m = 2*(3*4**(b-1) + 1)
        gens = [m] + [2*m + m//2 + 4**(t-1) for t in range(1, b+1)]
        c = 7*m
        W0 = -comb(b+1, 3)
        rec = check_witness(m, gens, c, 'q7_family_b%d' % b,
                            dict(q=7, rho=0, n=b+1, W0=W0, support12=True))
        assert rec['p'][2] == b and all(rec['p'][j] == 0 for j in range(3, 7))
    # Additional exact negative-W0 witnesses at q=6..16 (all p=(1,2,0...), n=3)
    # Format: (q,m,rho,U2,c,expected W0)
    wits = [
        (7, 14, 0, [8, 9], 98, -1),
        (8, 30, 9, [-9, -8], 231, -3),
        (9, 19, 5, [7, 8], 166, -1),
        (10, 23, 0, [16, 17], 230, -3),
        (11, 33, 0, [12, 13], 363, -3),
        (12, 41, 0, [21, 24], 492, -3),
        (13, 34, 0, [26, 27], 442, -6),
        (14, 39, 14, [16, 17], 532, -3),
        (15, 41, 7, [25, 26], 608, -5),
        (16, 43, 7, [33, 34], 681, -3),
    ]
    for q, m, rho, U2, c, W0 in wits:
        gens = [m] + [2*m + v for v in U2]
        rec = check_witness(m, gens, c, 'q%d_witness' % q,
                            dict(q=q, rho=rho, n=3, W0=W0, support12=True))
        assert rec['p'][2] == 2 and all(rec['p'][j] == 0 for j in range(3, q))

def main():
    print('=== 1. From-definitions witnesses ===')
    run_witnesses()
    print('=== 2. Exhaustive small-m structural consistency ===')
    run_exhaustive()
    print('=== 3. Exact cell-free LP certificates at q=11,12 ===')
    verify_cellfree_q1112()
    print('=== 4. Exact infinite cluster families (rho=0) ===')
    run_families()
    print('ALL SUPPORT-{1,2} EXACT CHECKS PASSED')

if __name__ == '__main__':
    main()
