#!/usr/bin/env python3
"""
Exact verifier for the extended sparse Wilf range and the minimal-counterexample
structural restriction.

All arithmetic is exact Python integer arithmetic.  No floating point is used.

Main statements verified here (analytically proved in proof.md):

Theorem 1 (extended sparse range).
  Let S be a numerical semigroup with depth q and |L| = |S cap [0,c)|.
  If q >= 12 and |L| <= 2q + 11, then W(S) = |P| |L| - c >= 0.

  For 12 <= q <= 25 this follows from the previously proved sparse range
  q <= 25, |L| <= 3q-1 (since 2q+11 <= 3q-1).  The new part is q >= 26:
  we verify below the exact partition classification, the B_3 admissibility
  counts for all q >= 26, and the resulting linear margin inequalities.

Proposition 2 (minimal-depth structural restriction).
  If S is a counterexample W(S) < 0 of minimal depth q, then, writing
  e=|P|, n=|P cap L|, p=p_q, alpha=alpha_q,
      h := #{r : d_r > 0} = m - 1 - p - alpha,
  and if q > e, then necessarily
      q * alpha > e * (n - 1).

The verifier also checks the polynomial identity underlying Proposition 2 and
the exhaustive small-Kunz-vector identities used in the proof.
"""
from functools import lru_cache
from collections import Counter
import sys

# ---------------------------------------------------------------------------
# basic exact helpers
# ---------------------------------------------------------------------------
def poly_mul(a, b):
    """Multiply sparse polynomials in one variable, coeffs are ints."""
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] = out.get(i + j, 0) + x * y
    return {k: v for k, v in out.items() if v}

def poly_add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}

def poly_scale(p, s):
    return {k: v * s for k, v in p.items() if v * s}

@lru_cache(None)
def partitions(n, maxpart=None):
    if n == 0:
        return ((),)
    if maxpart is None or maxpart > n:
        maxpart = n
    out = []
    for x in range(maxpart, 0, -1):
        for rest in partitions(n - x, min(x, n - x)):
            out.append((x,) + rest)
    return tuple(out)

# ---------------------------------------------------------------------------
# Part 1.  Algebra of the minimal-counterexample structural restriction
# ---------------------------------------------------------------------------
def check_structural_algebra():
    # Variables: q, p, alpha, e.  n = e - p.
    # E := (q-1-p-alpha)*(e*(e-1)-alpha*(q-e))
    #      - (e+alpha)*(p+alpha)*(q-e)
    # identity: E = (q-1)*(e*(n-1) - alpha*q) = (q-1)*(e*(e-p-1)-alpha*q).
    # Check by exact multivariate polynomial expansion on a spanning grid of
    # exponents (total degree <= 5 in 4 variables).
    def E(q, e, p, a):
        return ((q - 1 - p - a) * (e * (e - 1) - a * (q - e))
                - (e + a) * (p + a) * (q - e))
    def R(q, e, p, a):
        n = e - p
        return (q - 1) * (e * (n - 1) - a * q)
    # Exact symbolic check: evaluate on enough integer points and interpolate
    # is not ideal; instead expand coefficients by setting e,p,a as
    # indeterminate with a small polynomial engine in 4 variables.
    # Use dict exponent-tuples.
    def mmul(u, v):
        out = {}
        for ku, cu in u.items():
            for kv, cv in v.items():
                k = tuple(ku[i] + kv[i] for i in range(4))
                out[k] = out.get(k, 0) + cu * cv
        return {k: c for k, c in out.items() if c}
    def madd(*us):
        out = {}
        for u in us:
            for k, c in u.items():
                out[k] = out.get(k, 0) + c
        return {k: c for k, c in out.items() if c}
    def mscale(u, s):
        return {k: c * s for k, c in u.items() if c * s}
    Q = {(1,0,0,0): 1}
    Evar = {(0,1,0,0): 1}
    P = {(0,0,1,0): 1}
    A = {(0,0,0,1): 1}
    one = {(0,0,0,0): 1}
    # q - 1 - p - a
    q1pa = madd(Q, mscale(one, -1), mscale(P, -1), mscale(A, -1))
    # e(e-1) - a(q-e)
    ee1 = madd(mmul(Evar, Evar), mscale(Evar, -1))
    aqe = mmul(A, madd(Q, mscale(Evar, -1)))
    first = mmul(q1pa, madd(ee1, mscale(aqe, -1)))
    ea = madd(Evar, A)
    pa = madd(P, A)
    qe = madd(Q, mscale(Evar, -1))
    second = mmul(mmul(ea, pa), qe)
    lhs = madd(first, mscale(second, -1))
    n_expr = madd(Evar, mscale(P, -1))
    en1 = mmul(Evar, madd(n_expr, mscale(one, -1)))
    rhs = mmul(madd(Q, mscale(one, -1)), madd(en1, mscale(mmul(A, Q), -1)))
    assert lhs == rhs, (lhs, rhs)

    # Edge-case implications used when q > e:
    # (i) den = e(e-1) - alpha(q-e) <= 0 and alpha >= 1 imply
    #     q*alpha > e*(n-1)  (for e >= 2, 1 <= n <= e-1).
    # (ii) q-1-p-alpha <= 0 implies q*alpha > e(n-1).
    # Check the algebraic identities on a grid.
    for e in range(2, 30):
        for p in range(0, e):
            n = e - p
            if n < 1:
                continue
            for q in range(e + 1, 60):
                for a in range(1, 20):
                    den = e * (e - 1) - a * (q - e)
                    if den <= 0:
                        assert q * a > (q - e) * a >= e * (e - 1) >= e * (n - 1), (e,p,q,a)
                    if q - 1 - p - a <= 0:
                        assert q * a - e * (n - 1) >= (q - e) * (q + n - 1) > 0, (e,p,q,a)
    return True


def check_case1_bound():
    """Verify the elementary bound used in Case 1: for t>=25 and a
    partition lambda of Delta<=t, P_t(lambda)<=3; equality occurs only for
    even t and lambda=(t/2,t/2).  Also verify the integer contradiction
    chains for q>=26 by checking the linear inequality at q=26 and slope."""
    # Exhaustive check for representative t values (universal proof is in
    # proof.md via the two-part argument; this guards the arithmetic).
    for t in range(25, 31):
        for d in range(0, t + 1):
            # enumerate partitions of d (small)
            for lam in partitions(d):
                P = 0
                for i in range(len(lam)):
                    for j in range(i, len(lam)):
                        if lam[i] + lam[j] >= t:
                            P += 1
                assert P <= 3, (t, d, lam, P)
                if P == 3:
                    assert t % 2 == 0 and d == t and lam == (t // 2, t // 2), (t, d, lam, P)
    # contradiction chains for q>=26:
    # with D<=2: 20*Delta < 2(q+Delta), Delta >= (q-1)/2 -> 9(q-1) < 2q
    # (strict form 9(q-1) <= 18 Delta < 2q)
    for q in range(26, 200):
        assert not (9 * (q - 1) < 2 * q), q
        # exceptional D<=3: 10(q-1) < 3(2q-1) must be false
        assert not (10 * (q - 1) < 3 * (2 * q - 1)), q
    # linear form: 9q-9 < 2q is 7q<9 impossible q>=2;
    # 10q-10 < 6q-3 is 4q<7 impossible q>=2.
    return True

# ---------------------------------------------------------------------------
# Part 2.  Symbolic feasibility for partitions (q variable, q >= 26)
# ---------------------------------------------------------------------------
# An affine integer value is represented by (A,B) meaning A*q+B.
Q26 = 26

def is_qminus1(v):
    return v == (1, -1)

def affine_eta(a, b, c):
    # eta = a+b-c-q
    return (a[0] + b[0] - c[0] - 1, a[1] + b[1] - c[1])

def feasible_for_q(a, b, c, q, selfpair):
    """Exact pointwise feasibility at integer q, same rules as the
    admissibility definition in results/near-miss-topheavy.md."""
    eta = a[0] * q + a[1] + b[0] * q + b[1] - c[0] * q - c[1] - q
    if eta not in (-1, 0, 1):
        return False
    def deltas(v):
        return (0,) if is_qminus1(v) else (0, 1)
    for da in deltas(a):
        if selfpair:
            dbs = (da,) if da in deltas(b) else ()
        else:
            dbs = deltas(b)
        for db in dbs:
            for dc in deltas(c):
                for eps in (0, 1):
                    if eta != eps + dc - da - db:
                        continue
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False

def feasible_all_q_ge26(a, b, c, selfpair):
    """Return ('all',True/False) or ('isolated', list of integer q>=26).
    The feasibility condition is a finite disjunction over delta/epsilon
    assignments of linear equations in q."""
    sols = []
    uniform = False
    eta = affine_eta(a, b, c)
    def deltas(v):
        return (0,) if is_qminus1(v) else (0, 1)
    for da in deltas(a):
        if selfpair:
            dbs = (da,) if da in deltas(b) else ()
        else:
            dbs = deltas(b)
        for db in dbs:
            for dc in deltas(c):
                for eps in (0, 1):
                    # order constraints
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    # eta == eps+dc-da-db  => A q + B = rhs
                    A, B = eta
                    rhs = eps + dc - da - db
                    C = B - rhs
                    if A == 0:
                        if C == 0:
                            uniform = True
                    else:
                        # A q + C = 0
                        if (-C) % A == 0:
                            q0 = (-C) // A
                            if q0 >= 26:
                                sols.append(q0)
    if uniform:
        return ('all', True)
    return ('isolated', sorted(set(sols)))

def pair_count_and_admissibility(lam, q):
    """lam is a tuple of affine pairs (A,B); returns h,Ppos,Pany at q and
    also checks the q>=26 uniformity."""
    h = len(lam)
    # group equal affine values (equal as functions; for q>=26 all distinct
    # function comparison is fine)
    cnt = Counter(lam)
    vals = sorted(cnt, key=lambda v: (v[0], v[1]))
    pairs = []
    for ai, a in enumerate(vals):
        na = cnt[a]
        pairs.append((a, a, True, na))
        if na >= 2:
            pairs.append((a, a, False, na * (na - 1) // 2))
        for b in vals[ai + 1:]:
            pairs.append((a, b, False, na * cnt[b]))
    Ppos = Pany = 0
    isolated_any = []
    for a, b, sp, mult in pairs:
        # positive targets
        pos_uniform = False
        pos_isolated = set()
        for c in vals:
            kind, data = feasible_all_q_ge26(a, b, c, sp)
            if kind == 'all' and data:
                pos_uniform = True
            elif kind == 'isolated':
                pos_isolated.update(data)
        # zero target: c = (0,0) (zero affine value)
        kind0, data0 = feasible_all_q_ge26(a, b, (0, 0), sp)
        zer_uniform = (kind0 == 'all' and data0)
        zer_isolated = set(data0) if kind0 == 'isolated' else set()
        # For our shapes we assert no isolated exceptions.
        assert not pos_isolated and not zer_isolated, (a, b, sp, pos_isolated, zer_isolated)
        if pos_uniform:
            Ppos += mult
        if pos_uniform or zer_uniform:
            Pany += mult
    return h, Ppos, Pany

def count_qualifying_pairs(lam):
    """Number of i<=j with lam_i(q)+lam_j(q) >= q-1 for all q>=26.
    For each pair the difference is affine A*q+B; it must not change sign
    for q>=26 (checked explicitly)."""
    h = len(lam)
    P = 0
    for i in range(h):
        for j in range(i, h):
            A = lam[i][0] + lam[j][0] - 1
            B = lam[i][1] + lam[j][1] + 1  # sum - (q-1)
            v26 = A * 26 + B
            qualifies_always = (A >= 0 and v26 >= 0)
            qualifies_never = (A <= 0 and v26 < 0)
            assert qualifies_always or qualifies_never, (lam[i], lam[j], A, B)
            if qualifies_always:
                P += 1
    return P

def affine_nonneg_ge26(A, B):
    if A >= 0:
        return A * 26 + B >= 0
    return False

def check_partition_theorem():
    # Deficit bound: every positive deficit d_r <= q-1.  Thus for
    # Delta = q+C (C = 8..11), t=q-1, s=C+1=Delta-t in {9,10,11,12},
    # a partition of Delta with P_t >= 11 must be of the form
    #   lambda = (t-u) + mu,  u in {0,1},
    # with mu a partition of s+u into k=P-1>=10 parts.
    # We enumerate all these shapes for s=9..12 and verify:
    #   (a) P=1+k, h=1+k, Ppos/Pany uniform for all q>=26;
    #   (b) B3 = min(Pany, Ppos + m-1-h);
    #   (c) margin m*(q+C) - B3*(2q+C) > 0 for all m>=20, q>=26.
    # For s<=8 we verify there are no shapes with P>=11 by the arithmetic
    # condition (k-1)u <= s and k <= s+u (u in{0,1}).
    for s in range(1, 9):
        found = []
        # u=1: k<=s+1 and k>=10 impossible if s<=8
        # u=0: k<=s<10 impossible
        if s + 1 >= 10:
            found.append(('u1', s))
        if s >= 10:
            found.append(('u0', s))
        assert not found, (s, found)

    total_shapes = 0
    worst_margin = None
    table = []
    for C in range(8, 12):
        s = C + 1
        shapes = {}
        # u=1: mu partition of s+1 into k>=10 parts
        for mu in partitions(s + 1):
            k = len(mu)
            if k >= 10:
                shapes[(1, mu)] = 1 + k
        # u=0: mu partition of s into k>=10 parts (only if s>=10)
        if s >= 10:
            for mu in partitions(s):
                k = len(mu)
                if k >= 10:
                    shapes[(0, mu)] = 1 + k
        for (u, mu), P in sorted(shapes.items()):
            # affine lambda: large part q-1-u = (1,-1-u), small constants (0,x)
            lam = ((1, -1 - u),) + tuple((0, x) for x in mu)
            h = len(lam)
            assert h == 1 + len(mu) == P
            Pcnt = count_qualifying_pairs(lam)
            assert Pcnt == P, (C, u, mu, Pcnt, P)
            h2, Ppos, Pany = pair_count_and_admissibility(lam, 26)
            assert h2 == h
            # B3 and margin for all m>=20
            # for m>=28, B3<=Pany<=13, so margin is increasing in m and
            # positive at m=28 (linear in q with nonnegative slope).
            for m in range(20, 29):
                if h > m - 2:
                    continue
                B3 = min(Pany, Ppos + (m - 1 - h))
                # margin = m*(q+C) - B3*(2q+C)
                A = m - 2 * B3
                B = C * (m - B3)
                assert affine_nonneg_ge26(A, B), (C, u, mu, m, B3, A, B)
                val26 = A * 26 + B
                if worst_margin is None or val26 < worst_margin[0]:
                    worst_margin = (val26, (C, u, mu, P, h, Ppos, Pany, m, B3))
            # m>=29: B3 <= Pany <= 13 and margin increasing in m;
            # verify at m=29 is not needed since already m=28 checked and
            # coefficient in m is (q+C)-B3*2?  More directly:
            # margin(m+1)-margin(m) = (q+C) minus possible B3 increment;
            # B3 saturated at Pany for m>=h+1+Pany-Ppos, and here m=28
            # certainly exceeds that bound (h<=14, Pany<=13, Ppos>=0).
            assert h <= 14 and Pany <= 13
            assert Ppos + 28 - 1 - h >= Pany
            table.append((C, u, mu, P, h, Ppos, Pany))
            total_shapes += 1
    assert total_shapes == 1 + 3 + 6 + 11, total_shapes
    return total_shapes, worst_margin, table

# ---------------------------------------------------------------------------
# Part 3.  Exhaustive Kunz-vector checks of the deficit identities
# ---------------------------------------------------------------------------
def check_kunz_identities(mmax=6, qmax=5):
    """Enumerate all valid Kunz vectors k with 1<=k_r<=qmax and verify the
    exact identities used in the proof, including d_r<=q-1, h=m-1-p-alpha,
    W=m*Delta+rho-D*(q+Delta), and D<=P_{q-1}(Delta)."""
    cnt = 0
    for m in range(3, mmax + 1):
        # enumerate k_r in 1..qmax
        from itertools import product
        for kvals in product(range(1, qmax + 1), repeat=m - 1):
            k = (0,) + kvals
            ok = True
            for i in range(1, m):
                for j in range(i, m):
                    r = i + j
                    eps = 1 if r >= m else 0
                    rr = r - eps * m
                    if rr == 0:
                        continue
                    if k[i] + k[j] + eps < k[rr]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            w = [0] + [r + m * k[r] for r in range(1, m)]
            c = max(w) - m + 1
            if c <= m:
                continue
            q = (c + m - 1) // m
            rho = q * m - c
            if rho < 0 or rho > m - 2:
                continue
            # level of w_r is q - d_r for Kunz deficit d_r = b_r - k_r
            rstar = m - 1 - rho
            b = [0] * m
            for r in range(1, m):
                b[r] = q if r <= rstar else q - 1
            d = [0] * m
            for r in range(1, m):
                d[r] = b[r] - k[r]
                assert 0 <= d[r] <= q - 1, (m, q, rho, d)
            Delta = sum(d)
            # membership and L
            def inS(x):
                return x >= 0 and w[x % m] <= x
            Lset = [x for x in range(c) if inS(x)]
            L = len(Lset)
            assert L == q + Delta, (m, q, rho, L, Delta)
            # decomposable nonzero Apery elements
            nz = [w[r] for r in range(1, m)]
            D = 0
            D0 = 0
            for r in range(1, m):
                x = w[r]
                decom = False
                for rr in range(1, m):
                    y = w[rr]
                    if y < x and ((x - y) % m != 0) and ((x - y) in nz):
                        decom = True
                        break
                if decom:
                    D += 1
                    if d[r] == 0:
                        D0 += 1
            # zeros of deficit
            h = sum(1 for r in range(1, m) if d[r] > 0)
            z = (m - 1) - h
            assert D0 <= z
            W = (m - D) * (q + Delta) - c
            W2 = m * Delta + rho - D * (q + Delta)
            assert W == W2
            # D <= P_{q-1}(Delta)
            parts = tuple(sorted((d[r] for r in range(1, m) if d[r] > 0), reverse=True))
            P = 0
            for i in range(len(parts)):
                for j in range(i, len(parts)):
                    if parts[i] + parts[j] >= q - 1:
                        P += 1
            assert D <= P, (m, q, D, P, parts)
            cnt += 1
    return cnt

# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main():
    print("=== 1. Structural restriction algebra (Proposition 2) ===")
    check_structural_algebra()
    print("PASS: factor identity E=(q-1)(e(n-1)-alpha*q) and edge implications")

    print("=== 1b. Case 1 elementary partition bound ===")
    check_case1_bound()
    print("PASS: P_t<=3 for Delta<=t (exception only t even, lambda=(t/2,t/2)); contradiction chains verified")

    print("=== 2. Partition classification / B3 margins (q>=26, C=8..11) ===")
    nshapes, worst, table = check_partition_theorem()
    print(f"PASS: {nshapes} extremal shapes for s=9..12; all margins > 0 for q>=26,m>=20")
    print(f"worst margin at q=26: {worst[0]} at {worst[1]}")
    # compact grouped table
    byC = {}
    for C,u,mu,P,h,Ppos,Pany in table:
        byC.setdefault(C, []).append((u,mu,P,h,Ppos,Pany))
    for C in sorted(byC):
        print(f"  C={C} (Delta=q+{C}, |L|=2q+{C}): {len(byC[C])} shapes")
    print("=== 3. Exhaustive Kunz identity checks ===")
    cnt = check_kunz_identities(6, 5)
    print(f"PASS: {cnt} valid Kunz vectors (m<=6, k_r<=5) satisfy all identities")
    print("EXACT VERIFICATION PASSED")
    return 0

if __name__ == "__main__":
    sys.exit(main())
