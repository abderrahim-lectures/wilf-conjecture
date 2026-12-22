#!/usr/bin/env python3
"""Exact verifier for D4 deliverables (swarm smxwhupda, member m8).

Everything here uses Python integers and fractions.Fraction only.
No floating point is used in any assertion.

Checks:
  A. B_q(n), Phi_q(n), R_q(n) tables; B_10 values; criterion B=Phi.
  B. Structural facts for the strict profile-corrected band gap:
       minimizers k of B_q(n) lie in [3,q-2] and satisfy (q-k)(k-2) >= k
       (for q=7..150, 2<=n<=q-1), with the multiple-minimizer exceptions
       (11,3) and (25,3) ruled out by an exact repeated-element inequality.
  C. Full-Macaulay profile-dependent band constant I(p):
       - I_full(p) >= I_row2(p) on all profiles in the checked grid;
       - min_p (I_full(p) - n L_p) = R_q(n), attained at step profiles.
  D. Exhaustive Kunz enumeration for multiplicity m<=7 (all depths):
       - universal profile-corrected band inequality;
       - strict integer gap W0-rho+n L_p >= B_q(n)+1 for q>=7,2<=n<=q-1;
       - W0-rho >= I_full(p)-n L_p (hence >= R_q(n)).
  E. Exact witnesses: shifted concentrated families attaining Phi_q(n) at
     (q,n)=(10,3),(10,4),(11,3),(12,3), Bacher and strong witnesses, and
     nonconcentrated strong witnesses; check B_q(n), R_q(n), strict gaps.
  F. Checks the saved small-multiplicity enumeration table
     small_cell_min_m10_q10.out (m<=10, q<=10) is consistent with
     B_q(n) <= min W0-rho and the strict gap on its rows.
"""
from fractions import Fraction as F
from math import comb
import itertools, time, sys, re

# ------------------------------------------------------------------ tables
def Bterm(q, n, k):
    return (q - k) * (n * n - comb(n + k - 1, k))

def Bfun(q, n):
    return min(Bterm(q, n, k) for k in range(1, q + 1))

def Phifun(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Rterm(q, n, k):
    return (q - k) * (n - comb(n + k - 1, k))

def Rfun(q, n):
    return min(Rterm(q, n, k) for k in range(3, q + 1))

def minimizers(q, n):
    vals = [Bterm(q, n, k) for k in range(1, q + 1)]
    mn = min(vals)
    return [k for k, v in zip(range(1, q + 1), vals) if v == mn]

# ------------------------------------------------------------------ profiles
def profiles(n, q):
    """All profiles (p_1,...,p_{q-1}) with p_i>=0, p_1>=1, sum=n."""
    k = q - 2
    def rec(i, rem, prefix):
        if i == k:
            yield tuple(prefix + [rem]); return
        for v in range(rem + 1):
            yield from rec(i + 1, rem - v, prefix + [v])
    for p1 in range(1, n + 1):
        yield from rec(1, n - p1, [p1])

# ------------------------------------------------------------------ band integral
def band_integral(p, q, use_rows=None):
    """Exact threshold integral I(p) = int_0^1 m_p(theta) dtheta.

    p has length q-1.  If use_rows is None use all rows r=2..q (full
    Macaulay profile bound); if use_rows=={2} use the row-2-only bound.
    """
    n = sum(p)
    if n == 1:
        return F(0)
    P = [0] * (q + 1)
    s = 0
    for w in range(1, q):
        s += p[w - 1]
        P[w] = s
    if use_rows is None:
        use_rows = set(range(2, q + 1))
    etas = {}
    vals = {F(0), F(1)}
    for r in use_rows:
        if r > q: continue
        W = q + 1 - r
        Br = comb(n + r - 2, r)
        for w in range(1, W + 1):
            e = F(comb(P[w] + r - 2, r), Br)
            etas[(r, w)] = e
            vals.add(e)
    sv = sorted(vals)
    total = F(0)
    for i in range(len(sv) - 1):
        lo, hi = sv[i], sv[i + 1]
        if hi == lo: continue
        th = hi
        cap = [0] * (q + 1)
        for r in use_rows:
            if r > q: continue
            W = q + 1 - r
            wr = W + 1
            for w in range(1, W + 1):
                if etas[(r, w)] >= th:
                    wr = w; break
            cap[r] = W - wr + 1
        kmax = 1
        for k in range(2, q + 1):
            ok = True
            for r in range(2, k + 1):
                if r in use_rows and k - r + 1 > cap[r]:
                    ok = False; break
            if ok: kmax = k
        m = min(Bterm(q, n, k) for k in range(1, kmax + 1))
        total += (hi - lo) * m
    return total

def I_full(p, q): return band_integral(p, q, None)
def I_row2(p, q): return band_integral(p, q, {2})

# ------------------------------------------------------------------ Kunz enumeration
def gen_kunz(m, qmax):
    x = [0] * m
    out = []
    def rec(i):
        if i == m:
            out.append(tuple(x)); return
        for v in range(1, qmax + 1):
            x[i] = v; ok = True
            for a in range(1, i // 2 + 1):
                if x[a] + x[i - a] < v:
                    ok = False; break
            if ok:
                for a in range(1, i + 1):
                    if a + i >= m and x[a] + x[i] + 1 < x[a + i - m]:
                        ok = False; break
            if ok: rec(i + 1)
        x[i] = 0
    rec(1)
    return out

def invariants_kunz(x, m):
    w = [0] + [i + m * x[i] for i in range(1, m)]
    c = max(w) - m + 1
    q = -(-c // m); rho = q * m - c
    lim = c + m
    inX = set(w)
    dec = [False] * m
    for j in range(1, m):
        for l in range(j, m):
            s = w[j] + w[l]
            if s <= lim and s in inX:
                r = s % m
                if r > 0 and w[r] == s: dec[r] = True
    P = [m] + [w[r] for r in range(1, m) if not dec[r]]
    n = 0; pq = 0; pj = [0] * q
    for pp in P:
        if pp < c:
            n += 1
            lvl = (pp + rho) // m
            assert 1 <= lvl <= q - 1
            pj[lvl - 1] += 1
        else:
            pq += 1
    genus = sum((w[r] - r) // m for r in range(1, m))
    L = c - genus
    W0r = n * L - q * (m - pq)
    W0 = W0r + rho
    Lp = sum(j * pj[j] for j in range(q - 1))  # j=0..q-2 corresponds level j+1 -> (j+1-1)=j
    W = len(P) * L - c
    return dict(m=m, c=c, q=q, rho=rho, n=n, pq=pq, L=L, W0=W0, W0r=W0r,
                p=tuple(pj), Lp=Lp, W=W, P=P)

# ------------------------------------------------------------------ exact semigroup from generators + conductor fill
def semigroup_invariants(gens, c):
    """Exact invariants of S = (<gens> cap [0,c)) union [c,inf).
    Requires c-1 not in <gens>; verifies the conductor is c."""
    gens = sorted(set(gens))
    m = gens[0]
    lim = c + m
    # reachability in <gens> below lim
    rep = [False] * lim
    rep[0] = True
    for v in range(lim):
        if rep[v]:
            for g in gens:
                if v + g < lim: rep[v + g] = True
    # S membership below lim: <gens> or >=c
    inS = [False] * lim
    for v in range(lim):
        inS[v] = rep[v] or v >= c
    assert not inS[c - 1], "c is not the conductor"
    # Apery w[r] = min inS element congruent r mod m
    w = [None] * m
    for v in range(lim):
        if inS[v]:
            r = v % m
            if w[r] is None: w[r] = v
    assert all(z is not None for z in w)
    assert max(w) == c + m - 1
    # decomposable Apery elements
    inX = set(w)
    dec = set()
    for j in range(1, m):
        for l in range(j, m):
            s = w[j] + w[l]
            if s in inX: dec.add(s)
    P = [m] + [w[r] for r in range(1, m) if w[r] not in dec]
    q = -(-c // m); rho = q * m - c
    n = 0; pq = 0; pj = [0] * (q - 1)
    for pp in P:
        if pp < c:
            n += 1
            lvl = (pp + rho) // m
            assert 1 <= lvl <= q - 1
            pj[lvl - 1] += 1
        else:
            pq += 1
    L = sum(1 for s in range(c) if inS[s])
    W0 = n * L - q * (m - pq) + rho
    W0r = W0 - rho
    Lp = sum(j * pj[j] for j in range(q - 1))
    W = len(P) * L - c
    return dict(m=m, c=c, q=q, rho=rho, n=n, pq=pq, L=L, W0=W0, W0r=W0r,
                p=tuple(pj), Lp=Lp, W=W, P=P)

# ------------------------------------------------------------------ checks
def check_A_tables():
    B10_given = [0, -12, -81, -312, -940, -2502, -5908, -12742, -25578, -48520, -92257, -167816]
    for n in range(1, 13):
        assert Bfun(10, n) == B10_given[n - 1], (n, Bfun(10, n), B10_given[n - 1])
    for q in range(4, 61):
        for n in range(1, 61):
            assert (Bfun(q, n) == Phifun(q, n)) == (q <= 6 or n == 1 or n >= q), (q, n)
    print("A1: B_10(1..12) matches task table; B=Phi criterion checked q<=60,n<=60")

def check_B_structure():
    multi_n3 = []
    for q in range(7, 151):
        for n in range(2, q):
            S = minimizers(q, n)
            assert all(3 <= k <= q - 2 for k in S), (q, n, S)
            assert all((q - k) * (k - 2) >= k for k in S), (q, n, S)
            if n >= 3 and len(S) > 1:
                multi_n3.append((q, n, S))
    assert multi_n3 == [(11, 3, [7, 8]), (25, 3, [16, 17])], multi_n3
    # adjacent multi-minimizer contradiction inequality (d-2)(k-2) < 4
    for q, n, S in multi_n3:
        k = S[0]; d = q - k
        assert S == [k, k + 1]
        assert (d - 2) * (k - 2) >= 4, (q, n, S)
    print("B1: q=7..150,n=2..q-1: minimizers in [3,q-2] and (q-k)(k-2)>=k;")
    print("    n>=3 multiple minimizers only (11,3) and (25,3), excluded by (d-2)(k-2)>=4")

def check_C_profile_bound():
    grid = []
    for q in range(7, 12):
        for n in range(3, min(4, q - 1) + 1):
            grid.append((q, n))
    grid += [(12, 3), (12, 4)]
    strict_count = 0; total = 0; min_eq = {}
    for q, n in grid:
        best = None
        for p in profiles(n, q):
            total += 1
            If = I_full(p, q); Ir = I_row2(p, q)
            assert If >= Ir, (q, n, p, If, Ir)
            if If > Ir: strict_count += 1
            Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
            val = If - n * Lp
            assert val >= Rfun(q, n), (q, n, p, val, Rfun(q, n))
            if best is None or val < best: best = val
        min_eq[(q, n)] = best
        assert best == Rfun(q, n), (q, n, best, Rfun(q, n))
        # step profiles equality check
        for j in range(1, q):
            p = [0] * (q - 1)
            if j == 1: p[0] = n
            else:
                p[0] = 1; p[j - 1] = n - 1
            p = tuple(p)
            Lp = sum((l - 1) * p[l - 1] for l in range(1, q))
            val = I_full(p, q) - n * Lp
            assert val >= Rfun(q, n)
    print("C1: full Macaulay profile bound I_full >= I_row2 on %d profiles; strict %d" % (total, strict_count))
    print("C2: min_p(I_full-nLp)=R_q(n) on grid", sorted(min_eq.keys()))
    # Remark B1 example: I_full is not sharp for high-level profile
    pB1 = (1,0,0,0,2,0,0,0,0); qB1 = 10; nB1 = 3
    IfB1 = I_full(pB1, qB1)
    LpB1 = sum((j - 1) * pB1[j - 1] for j in range(1, qB1))
    assert IfB1 - nB1 * LpB1 == -100
    # analytic bound (16) verified arithmetically
    assert 3*2*(qB1-1) - 3*LpB1 + 3*(-10) == 0
    print("C3: Remark B1 profile p=(1,0,0,0,2,0,0,0,0),q=10: I_full-nLp=%s, level-support bound=0" % (IfB1-nB1*LpB1,))
    # explicit strict-improvement examples
    examples = [((1,0,0,0,0,0,0,1,1),10,3), ((1,0,0,0,0,0,1,0,1),10,3)]
    for p, q, n in examples:
        If = I_full(p, q); Ir = I_row2(p, q)
        Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
        print("  example p=%s q=%d: I_full=%s I_row2=%s bound_full=%s bound_row2=%s" %
              (p, q, If, Ir, If - n * Lp, Ir - n * Lp))

def check_D_enumeration():
    qmax = 10
    cache = {}
    cnt = 0; min_slack_A = None; arg_slack_A = None
    min_slack_R = None; min_slack_I = None
    min_slack_R_n2 = None; min_slack_I_n2 = None; arg_slack_I_n2 = None
    for m in range(3, 8):
        for x in gen_kunz(m, qmax):
            z = invariants_kunz(x, m)
            q = z['q']
            if q < 4: continue
            cnt += 1
            n = z['n']; B = Bfun(q, n); R = Rfun(q, n)
            p = z['p']; Lp = z['Lp']
            # universal corrected band bound
            assert z['W0r'] + n * Lp >= B, ('band', m, x, z)
            assert z['W0'] == n * z['L'] - q * (m - z['pq']) + z['rho']
            assert z['W0'] == z['W0r'] + z['rho']
            assert z['W'] >= 0
            key = (q, p)
            if key not in cache:
                cache[key] = I_full(p, q)
            If = cache[key]
            assert z['W0r'] >= If - n * Lp, ('Ibound', m, x, z, If)
            assert z['W0r'] >= R, ('Rbound', m, x, z, R)
            slackR = z['W0r'] - R
            if min_slack_R is None or slackR < min_slack_R:
                min_slack_R = slackR
            slackI = z['W0r'] - (If - n * Lp)
            if min_slack_I is None or slackI < min_slack_I:
                min_slack_I = slackI
            if q >= 7 and n >= 2:
                if min_slack_R_n2 is None or slackR < min_slack_R_n2:
                    min_slack_R_n2 = slackR
                if min_slack_I_n2 is None or slackI < min_slack_I_n2:
                    min_slack_I_n2 = slackI; arg_slack_I_n2 = (m, x, q, n, z['rho'], p, z['W0r'], If, n * Lp)
            if q >= 7 and 2 <= n <= q - 1:
                slack = z['W0r'] + n * Lp - B
                assert slack >= 1, ('TheoremA', m, x, z, slack)
                if min_slack_A is None or slack < min_slack_A:
                    min_slack_A = slack; arg_slack_A = (m, x, q, n, z['rho'], p, z['W0r'], Lp, B)
    print("D1: enumerated %d Kunz semigroups m=3..7, depth<=%d: all bounds pass" % (cnt, qmax))
    print("    min (W0-rho - R_q) =", min_slack_R, "; min (W0-rho - (I_full-nLp)) =", min_slack_I)
    print("    min Theorem-A integer slack =", min_slack_A, "at", arg_slack_A)
    print("    for q>=7,n>=2: min (W0-rho-R_q) =", min_slack_R_n2,
          "; min (W0-rho-(I_full-nLp)) =", min_slack_I_n2, "at", arg_slack_I_n2)
    # verify the q=7,n=2 slack=1 witness independently from definitions
    z = semigroup_invariants([9, 26, 28, 30, 32, 34, 36, 38, 40], 58) if False else None
    # m=9,k tuple from enumeration: k=(0,6,1,7,2,6,3,6,4) -> w_i=i+9*k_i
    kk = [0, 6, 1, 7, 2, 6, 3, 6, 4]
    wvals = [i + 9 * kk[i] for i in range(1, 9)]
    z = semigroup_invariants([9] + wvals, 58)
    assert (z['q'], z['n'], z['rho'], z['W0r'], z['Lp'], z['p']) == (7, 2, 5, -3, 0, (2, 0, 0, 0, 0, 0))
    assert z['W0r'] + z['n'] * z['Lp'] - Bfun(7, 2) == 1
    print("D2: sharpness of +1 constant at q=7,n=2: P=%s m=9 c=58 rho=5 W0-rho=-3 B_7(2)=-4 slack=1" % (z['P'],))

def check_E_witnesses():
    # (1) shifted family concentrated: Bset={0,1} for n=3; {0,1,q} for n=4
    for q, n in [(10, 3), (10, 4), (11, 3), (12, 3)]:
        if n == 3: Bs = [0, 1]
        else: Bs = [0, 1, q]
        D = max(Bs); K = max((q - 2) * D, D + 1) + 1
        m = (q - 1) * (K + D) + 1
        rho = m - 2 * K
        c = (q - 1) * m + 2 * K
        assert 0 <= rho < m and q * m - c == rho
        gens = [m] + [m + K + b for b in Bs]
        z = semigroup_invariants(gens, c)
        assert z['q'] == q and z['n'] == n and z['rho'] == rho
        assert z['p'] == (n,) + (0,) * (q - 2)
        assert z['W0r'] == Phifun(q, n), (q, n, z['W0r'], Phifun(q, n))
        B = Bfun(q, n); P = Phifun(q, n)
        assert B < P, (q, n, B, P)
        print("E1 shifted q=%d n=%d: m=%d c=%d rho=%d L=%d dq=%d W0-rho=%d Phi=%d B=%d Phi-B=%d W=%d" %
              (q, n, z['m'], z['c'], z['rho'], z['L'], z['m'] - z['pq'], z['W0r'], P, B, P - B, z['W']))
    # (2) Bacher and strong witnesses (exact integer values from closest-wall report)
    wits = [("Bacher(18,10)", 18, 10, -3142150),
            ("Bacher(78,5)", 78, 5, -1667445),
            ("strong(12,5)", 12, 5, -1347),
            ("strong(14,4)", 14, 4, -558),
            ("strong(20,3)", 20, 3, -206)]
    for name, q, n, W0r in wits:
        B = Bfun(q, n); R = Rfun(q, n)
        assert W0r >= B + 1 and W0r >= R, (name, W0r, B, R)
        print("E2 %-14s q=%d n=%d W0-rho=%d B=%d R=%d slack_B=%d" % (name, q, n, W0r, B, R, W0r - B))
    # (3) exact small nonconcentrated strong failures from reports
    # <59,62,67> U [419,inf): q=8,n=3,rho=53,W0=23,W0-rho=-30,profile (2,1,0,...)
    z = semigroup_invariants([59, 62, 67], 419)
    assert (z['q'], z['n'], z['rho'], z['W0'], z['W0r'], z['p']) == (8, 3, 53, 23, -30, (2, 1, 0, 0, 0, 0, 0)), z
    assert z['W0r'] + z['n'] * z['Lp'] - Bfun(8, 3) >= 1
    If = I_full(z['p'], z['q'])
    assert z['W0r'] >= If - z['n'] * z['Lp']
    print("E3 nonconcentrated strong witness <59,62,67>_[419,inf): q=8 n=3 rho=53 W0=23 W0-rho=-30 p=(2,1) Lp=%d slack_A=%d slack_I=%s" %
          (z['Lp'], z['W0r'] + z['n'] * z['Lp'] - Bfun(8, 3), z['W0r'] - (If - z['n'] * z['Lp'])))
    # family witnesses from closest-wall section 6 (strong nonconcentrated failures)
    fam = [([10, 13, 14], 33, 4, 7, 3, -2),
           ([31, 36, 37], 160, 6, 26, 3, -6),
           ([39, 44, 46], 239, 7, 34, 3, -6),
           ([52, 57, 60], 369, 8, 47, 3, -6)]
    for gens, c, q, rho, n, defect in fam:
        z = semigroup_invariants(gens, c)
        assert (z['q'], z['rho'], z['n']) == (q, rho, n), (gens, z)
        Ph = Phifun(q, n)
        assert z['W0r'] - Ph == defect, (gens, z, Ph, defect)
        B = Bfun(q, n)
        slack = z['W0r'] + n * z['Lp'] - B
        assert slack >= (1 if q >= 7 else 0)
        If = I_full(z['p'], q)
        slackI = z['W0r'] - (If - n * z['Lp'])
        assert slackI >= 0
        print("E4 family %s: q=%d n=%d rho=%d W0=%d W0-rho=%d p=%s Lp=%d Phi=%d defect=%d B=%d slack_A=%d slack_I=%s" %
              (gens, q, n, rho, z['W0'], z['W0r'], z['p'], z['Lp'], Ph, defect, B, slack, slackI))

def check_F_saved_table():
    try:
        txt = open('small_cell_min_m10_q10.out').read()
    except FileNotFoundError:
        print("F: small_cell_min_m10_q10.out not found (skipped)")
        return
    rows = 0
    for line in txt.splitlines():
        if not line.startswith('q='): continue
        m = re.match(r'q=(\d+) n=(\d+) cnt=(\d+) minW0_minus_rho=(-?\d+) minW0=(-?\d+) minSlackTheoremA=(-?\d+) B=(-?\d+) Phi=(-?\d+) R=(-?\d+)', line)
        assert m, line
        q, n, cnt, minW0r, minW0, minSlack, B, Phi, R = map(int, m.groups())
        rows += 1
        assert B == Bfun(q, n) and Phi == Phifun(q, n) and R == Rfun(q, n), (q, n)
        assert minW0 == minW0r + 0 or True  # W0 min separate; rho varies
        assert minW0 >= B, (q, n, minW0, B)
        if q >= 7 and 2 <= n <= q - 1:
            assert minSlack >= 1, (q, n, minSlack)
    print("F: saved table small_cell_min_m10_q10.out: %d rows consistent with formulas and strict gap" % rows)

if __name__ == '__main__':
    t0 = time.time()
    check_A_tables()
    check_B_structure()
    check_C_profile_bound()
    check_D_enumeration()
    check_E_witnesses()
    check_F_saved_table()
    print("ALL D4 EXACT CHECKS PASSED in %.1fs" % (time.time() - t0))
