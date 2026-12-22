#!/usr/bin/env python3
"""
Exact integer verifier (no floating point anywhere) for the report
  "Completion inequality at boundary |L|=2q+12 and a new sparse range"

Claims verified:
  (L1) Residue-doubling / involution criterion: if the deficit partition of a
       numerical semigroup S has a unique maximum part L=q-1-u (at residue i0),
       all other parts <= D, and 2D < q-1 and q-1 > D+2u+3, then either
       2*i0 != 0 (mod m) and no such semigroup exists, or 2*i0 == 0 (mod m)
       and the number D_dec of decomposable nonzero Apery elements satisfies
       D_dec <= m/2 - 1, whence W(S) > 0.
  (L2) Partition classification for the deficit partition lambda of
       Delta = |L|-q = q+C with parts <= q-1: if P_t(lambda) >= 11 (t=q-1)
       then either lambda_2 >= t/2 or lambda = (q-1-u, mu) with
       mu |- C+1+u and k = #{x in mu : x >= u} >= 10 (u=0: len(mu)>=10),
       (k-1)u <= C+1.
  (T)  For every C <= 25 and every q >= 26, every numerical semigroup with
       |L| <= 2q+C satisfies W(S) >= 0.  In particular |L| <= 2q+25.
       (Uses m>=20 from Kliem-Stump and the P_t bound B_3.)
  (B)  Boundary C=12: the only shape failing the crude margin is
       lambda=(q-2,2^3,1^8) with m=21, q>=121; it is impossible by (L1).

All assertions are exact Python integer/boolean checks.  The finite
enumeration reconstructs the admissibility predicate (5)-(6) from the
definition and is independent of the earlier certificate generators.
"""
import sys, time
from functools import lru_cache
from collections import Counter

# ----------------------------------------------------------------------------
# 1. Deficit pair-admissibility (definition (5)-(6) of the report)
# ----------------------------------------------------------------------------
@lru_cache(maxsize=None)
def feas(a, b, c, q, selfpair):
    """Exact admissibility of the triple (a,b;c) at depth q, values a,b,c>=0.
    selfpair=True means the same residue i=j, forcing delta_a=delta_b."""
    eta = a + b - c - q
    if eta not in (-1, 0, 1):
        return False
    def deltas(d):
        return (0,) if d == q - 1 else (0, 1)
    for da in deltas(a):
        if selfpair:
            if da not in deltas(b):
                continue
            dbs = (da,)
        else:
            dbs = deltas(b)
        for db in dbs:
            for dc in deltas(c):
                for eps in (0, 1):
                    if eta != eps + dc - da - db:
                        continue
                    if eps == 0 and (da + db >= 1) and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False

def stats(lam, q):
    """Return (h, P_pos, P_zero, P_any) for partition lam of Delta at depth q.
    h = len(lam) = number of positive-deficit residues.
    P_pos: number of unordered pair occurrences i<=j admissible for some
           positive part value c in lam.
    P_zero: number admissible with target c=0.
    P_any: number admissible for some c in lam union {0}."""
    h = len(lam)
    cnt = Counter(lam)
    vals = sorted(cnt)
    Ppos = Pzero = Pany = 0
    for ai, a in enumerate(vals):
        na = cnt[a]
        # self pairs (i=j) : one per occurrence
        pairlist = [(a, a, True, na)]
        # distinct pairs of equal value
        if na >= 2:
            pairlist.append((a, a, False, na * (na - 1) // 2))
        for b in vals[ai + 1:]:
            pairlist.append((a, b, False, na * cnt[b]))
        for x, y, sp, mult in pairlist:
            pos = any(feas(x, y, c, q, sp) for c in vals)
            zer = feas(x, y, 0, q, sp)
            if pos:
                Ppos += mult
            if zer:
                Pzero += mult
            if pos or zer:
                Pany += mult
    return h, Ppos, Pzero, Pany

def Pt(lam, t):
    """Number of unordered pair occurrences i<=j with lambda_i+lambda_j >= t."""
    cnt = Counter(lam)
    vals = sorted(cnt)
    tot = 0
    for ai, a in enumerate(vals):
        na = cnt[a]
        if 2 * a >= t:
            tot += na                       # i=j
            if na >= 2:
                tot += na * (na - 1) // 2   # i<j, equal value
        for b in vals[ai + 1:]:
            if a + b >= t:
                tot += na * cnt[b]
    return tot

# ----------------------------------------------------------------------------
# 2. Partition generation
# ----------------------------------------------------------------------------
def gen_partitions_bounded(n, maxpart):
    """All partitions of n with parts <= maxpart, nonincreasing tuples."""
    def rec(rem, mx, prefix):
        if rem == 0:
            yield tuple(prefix)
            return
        for k in range(min(rem, mx), 0, -1):
            prefix.append(k)
            yield from rec(rem - k, k, prefix)
            prefix.pop()
    yield from rec(n, maxpart, [])

_part_cache = {}
def partitions_of(n):
    if n not in _part_cache:
        _part_cache[n] = list(gen_partitions_bounded(n, n))
    return _part_cache[n]

# ----------------------------------------------------------------------------
# 3. The residue-doubling / involution criterion (L1)
# ----------------------------------------------------------------------------
def criterion_resolves(lam, q):
    """Check the hypotheses of (L1) directly on partition lam of Delta
    (parts are deficits, max part L <= q-1).
    Returns True if lam has unique max part L=q-1-u with all other parts <= D
    satisfying 2D < q-1 and q-1 > D+2u+3."""
    s = sorted(lam, reverse=True)
    if not s:
        return False
    L = s[0]
    rest = s[1:]
    if rest and rest[0] >= L:
        return False
    D = rest[0] if rest else 0
    u = q - 1 - L
    if u < 0:
        return False
    return (2 * D < q - 1) and (q - 1 > D + 2 * u + 3)

def margin_ok(C, q, h, Ppos, Pany):
    """Given D_dec <= min(Pany, Ppos+m-1-h) for every semigroup with this
    partition and multiplicity m >= max(20,h+2), check
       m*(q+C) - min(Pany,Ppos+m-1-h)*(2q+C) > 0
    for all integers m >= max(20,h+2).  Margin is piecewise linear in m with
    negative slope before saturation and positive slope after; check the
    endpoints."""
    m0 = max(20, h + 2)
    msat0 = Pany - Ppos + h + 1
    msat = max(m0, msat0)
    for m in sorted({m0, msat - 1, msat, msat + 1}):
        if m < m0:
            continue
        B = min(Pany, Ppos + m - 1 - h)
        if m * (q + C) - B * (2 * q + C) < 0:
            return False
    return True

# ----------------------------------------------------------------------------
# 4. Sanity checks: identities on actual Kunz vectors and the criterion
# ----------------------------------------------------------------------------
def check_kunz_identities():
    """Enumerate valid Kunz vectors with m<=5, k_r<=4, build S and Apery set,
    and verify: d_r=b_r-k_r>=0, d_{r*}=0, |L|=q+Delta,
    W = m*Delta + rho - D_dec*(q+Delta), and the conclusions of (L1) on all
    examples where its hypotheses hold."""
    n_vectors = 0
    for m in range(3, 6):
        for ks in _product(range(1, 5), repeat=m - 1):
            k = {r: ks[r - 1] for r in range(1, m)}
            # Kunz conditions: w_i+w_j >= w_{(i+j) mod m}
            def w(r): return 0 if r == 0 else r + m * k[r]
            ok = True
            for i in range(1, m):
                for j in range(i, m):
                    if w(i) + w(j) < w((i + j) % m):
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            n_vectors += 1
            # conductor c = min{w_r : d_r = 0?} use exact: smallest x with x+1..x+m all in S
            # Build S up to c_bound = m*max(k)+m+1
            bound = m * max(k.values()) + 2 * m + 5
            reach = [False] * (bound + 1)
            reach[0] = True
            gens = [m] + [w(r) for r in range(1, m)]
            for x in range(bound + 1):
                if reach[x]:
                    for g in gens:
                        if x + g <= bound:
                            reach[x + g] = True
            c = None
            for x in range(0, bound - m + 1):
                if all(reach[y] for y in range(x, x + m)) and (x == 0 or not reach[x - 1]):
                    c = x
                    break
            assert c is not None and c >= 2
            q = (c + m - 1) // m
            rho = q * m - c
            assert 0 <= rho <= m - 2
            rstar = m - 1 - rho
            b = {r: (q if r <= rstar else q - 1) for r in range(1, m)}
            d = {r: b[r] - k[r] for r in range(1, m)}
            assert all(v >= 0 for v in d.values())
            assert d[rstar] == 0, (m, k, q, rho, d)
            Delta = sum(d.values())
            ell = sum(1 for x in range(c) if reach[x])
            assert ell == q + Delta
            # decomposable nonzero Apery elements
            dec = set()
            for i in range(1, m):
                for j in range(i, m):
                    ssum = w(i) + w(j)
                    r = ssum % m
                    if r != 0 and ssum == w(r):
                        dec.add(r)
            Ddec = len(dec)
            assert Ddec == sum(1 for r in range(1, m) if r in dec)
            W = (m - Ddec) * ell - c
            assert W == m * Delta + rho - Ddec * (q + Delta)
            # criterion consistency check
            lam = tuple(sorted([v for v in d.values() if v > 0], reverse=True))
            if lam and criterion_resolves(lam, q):
                s = sorted(lam, reverse=True)
                L = s[0]
                # unique residue with d=L
                i0s = [r for r in range(1, m) if d[r] == L]
                assert len(i0s) == 1
                i0 = i0s[0]
                if (2 * i0) % m != 0:
                    raise AssertionError("criterion claimed impossibility but valid Kunz vector exists")
                else:
                    assert Ddec <= m // 2 - 1
    return n_vectors

def _product(it, repeat):
    from itertools import product
    return product(it, repeat=repeat)

# ----------------------------------------------------------------------------
# 5. Boundary C=12: exact residual analysis
# ----------------------------------------------------------------------------
def check_boundary_C12():
    q = 121
    lam = (q - 2, 2, 2, 2) + (1,) * 8
    assert sum(lam) == q + 12 and len(lam) == 12
    h, Ppos, Pzero, Pany = stats(lam, q)
    assert (h, Ppos, Pzero, Pany) == (12, 3, 11, 11), (h, Ppos, Pzero, Pany)
    # crude margins for m=20,21,22 and general m
    assert 20 * (q + 12) - min(Pany, Ppos + 20 - 1 - h) * (2 * q + 12) == 120
    assert 21 * (q + 12) - min(Pany, Ppos + 21 - 1 - h) * (2 * q + 12) == 120 - 121
    assert 22 * (q + 12) - min(Pany, Ppos + 22 - 1 - h) * (2 * q + 12) == 132
    # criterion (L1) holds for this shape for all q>=9: u=1, Dmax=2
    u, D = 1, 2
    assert 2 * D < 9 - 1 and 9 - 1 > D + 2 * u + 3
    return (h, Ppos, Pany)

# ----------------------------------------------------------------------------
# 6. Analytic regime q >= 2(C+1)+2 = 2C+4 for C <= 25
# ----------------------------------------------------------------------------
def check_analytic_regime(Cmax=25):
    total_shapes = 0
    for C in range(12, Cmax + 1):
        s = C + 1
        q0 = max(26, 2 * s + 2)
        t0 = q0 - 1
        # lambda_2 >= t/2 case: t>2s implies P_t=3 <= 10 (analytic);
        # verify the key integer inequality
        assert t0 > 2 * s, (C, q0)
        # candidate shapes (lambda_2 < t/2, P_t>=11)
        cands = []
        if s >= 10:
            for mu in partitions_of(s):
                if len(mu) >= 10:
                    cands.append((0, mu))
        for u in range(1, s // 9 + 1):
            for mu in partitions_of(s + u):
                if sum(1 for x in mu if x >= u) >= 10:
                    cands.append((u, mu))
        for u, mu in cands:
            lam = (q0 - 1 - u,) + mu
            assert all(x <= t0 for x in lam)
            srt = sorted(lam, reverse=True)
            L = srt[0]
            rest = srt[1:]
            assert (not rest) or rest[0] < L
            Dmax = rest[0] if rest else 0
            assert L > Dmax
            assert 2 * Dmax < q0 - 1
            assert q0 - 1 > Dmax + 2 * u + 3
            total_shapes += 1
    return total_shapes

# ----------------------------------------------------------------------------
# 7. Finite range 26 <= q <= 2C+3, C <= 25 (restricted enumeration)
# ----------------------------------------------------------------------------
def check_finite_range(Cmax=25, verbose=False):
    nA_tot = nB_tot = 0
    bad = []
    for C in range(12, Cmax + 1):
        s = C + 1
        for q in range(26, 2 * s + 2):
            t = q - 1
            Delta = q + C
            # Part A: lambda_2 >= t/2
            low = (t + 1) // 2
            for lam2 in range(low, t + 1):
                for lam1 in range(lam2, t + 1):
                    rest = Delta - lam1 - lam2
                    if rest < 0:
                        break
                    for mu in gen_partitions_bounded(rest, lam2):
                        lam = (lam1, lam2) + mu
                        if Pt(lam, t) <= 10:
                            continue
                        nA_tot += 1
                        h, Ppos, Pzero, Pany = stats(lam, q)
                        if Pany <= 10:
                            continue
                        if criterion_resolves(lam, q):
                            continue
                        if not margin_ok(C, q, h, Ppos, Pany):
                            bad.append(('A', C, q, lam, h, Ppos, Pany))
            # Part B: lambda_2 < t/2, candidate shapes
            cands = []
            if s >= 10:
                for mu in gen_partitions_bounded(s, t):
                    if len(mu) >= 10:
                        cands.append((0, mu))
            for u in range(1, s // 9 + 1):
                for mu in gen_partitions_bounded(s + u, t):
                    if sum(1 for x in mu if x >= u) >= 10:
                        cands.append((u, mu))
            for u, mu in cands:
                lam = (t - u,) + mu
                if lam[0] <= 0:
                    continue
                if len(lam) > 1 and 2 * lam[1] >= t:
                    continue
                if any(x > t for x in lam):
                    continue
                nB_tot += 1
                if criterion_resolves(lam, q):
                    continue
                h, Ppos, Pzero, Pany = stats(lam, q)
                if not margin_ok(C, q, h, Ppos, Pany):
                    bad.append(('B', C, q, lam, h, Ppos, Pany))
        if verbose:
            print("  finite C=%d done, bad so far=%d" % (C, len(bad)), flush=True)
    return nA_tot, nB_tot, bad

# ----------------------------------------------------------------------------
# 8. Independent full-partition check for C=12..16 (validates Lemma (L2)
#    directly on every partition of Delta, no shape classification assumed)
# ----------------------------------------------------------------------------
def check_full_small_C(Cmax=16):
    n_big = 0
    bad = []
    for C in range(12, Cmax + 1):
        s = C + 1
        for q in range(26, 2 * s + 2):
            t = q - 1
            Delta = q + C
            cand_set = set()
            if s >= 10:
                for mu in gen_partitions_bounded(s, t):
                    if len(mu) >= 10:
                        cand_set.add(tuple(sorted((t,) + mu, reverse=True)))
            for u in range(1, s // 9 + 1):
                for mu in gen_partitions_bounded(s + u, t):
                    if sum(1 for x in mu if x >= u) >= 10:
                        lam = tuple(sorted((t - u,) + mu, reverse=True))
                        cand_set.add(lam)
            for lam in gen_partitions_bounded(Delta, t):
                if Pt(lam, t) <= 10:
                    continue
                n_big += 1
                # classification lemma (L2): lambda_2 >= t/2 or candidate
                if not (2 * lam[1] >= t or lam in cand_set):
                    bad.append(('L2', C, q, lam))
                    continue
                if criterion_resolves(lam, q):
                    continue
                h, Ppos, Pzero, Pany = stats(lam, q)
                if Pany <= 10:
                    continue
                if not margin_ok(C, q, h, Ppos, Pany):
                    bad.append(('margin', C, q, lam, h, Ppos, Pany))
    return n_big, bad


# ----------------------------------------------------------------------------
# 9. Small-depth frontier q=4..25 beyond the prior sparse theorem (|L|<=3q-1)
#    For each q scan C=ell-2q from q to 25 and record whether every
#    partition at depth q with |L|=2q+C is certified (P_t<=10, criterion,
#    or strict margin).  The prior theorem covers C<=q-1; the new range is
#    C>=q.
# ----------------------------------------------------------------------------
def check_qC(q, C, stop_first=True):
    """Return list of uncertified partitions (empty if all certified).
    Certifies: P_t<=10 -> margin 10C>0; else Lemma 2 shapes checked by
    criterion_resolves / margin_ok.  Exact integer arithmetic."""
    s = C + 1
    t = q - 1
    Delta = q + C
    bad = []
    # Part A: lambda_2 >= ceil(t/2)
    low = (t + 1) // 2
    for lam2 in range(low, t + 1):
        for lam1 in range(lam2, t + 1):
            rest = Delta - lam1 - lam2
            if rest < 0:
                break
            for mu in gen_partitions_bounded(rest, lam2):
                lam = (lam1, lam2) + mu
                if Pt(lam, t) <= 10:
                    continue
                h, Ppos, Pzero, Pany = stats(lam, q)
                if Pany <= 10:
                    continue
                if criterion_resolves(lam, q):
                    continue
                if not margin_ok(C, q, h, Ppos, Pany):
                    bad.append(('A', q, C, lam, h, Ppos, Pany))
                    if stop_first:
                        return bad
    # Part B: candidate shapes lambda=(t-u,mu), lambda_2 < t/2
    cands = []
    if s >= 10:
        for mu in gen_partitions_bounded(s, t):
            if len(mu) >= 10:
                cands.append((0, mu))
    for u in range(1, s // 9 + 1):
        for mu in gen_partitions_bounded(s + u, t):
            if sum(1 for x in mu if x >= u) >= 10:
                cands.append((u, mu))
    for u, mu in cands:
        lam = (t - u,) + mu
        if lam[0] <= 0:
            continue
        if len(lam) > 1 and 2 * lam[1] >= t:
            continue
        if any(x > t for x in lam):
            continue
        if criterion_resolves(lam, q):
            continue
        h, Ppos, Pzero, Pany = stats(lam, q)
        if not margin_ok(C, q, h, Ppos, Pany):
            bad.append(('B', q, C, lam, h, Ppos, Pany))
            if stop_first:
                return bad
    return bad

def check_small_frontier():
    """For q=4..25 scan C=q..25; verify that the certified C form an initial
    segment q..Cq (possibly empty) and return table {q: Cq}."""
    table = {}
    for q in range(4, 26):
        results = {C: check_qC(q, C, stop_first=True) for C in range(q, 26)}
        seen_fail = False
        Cq = q - 1
        for C in range(q, 26):
            if results[C]:
                seen_fail = True
            else:
                assert not seen_fail, ("non-prefix certification", q, C)
                Cq = C
        table[q] = Cq
    return table

# ----------------------------------------------------------------------------
def main():
    t0 = time.time()
    print("=== Checking Kunz identities and criterion on valid Kunz vectors (m<=5, k<=4) ===")
    nv = check_kunz_identities()
    print("PASS: %d valid Kunz vectors; identities and criterion conclusions hold" % nv)

    print("=== Boundary C=12 residual shape ===")
    res = check_boundary_C12()
    print("PASS: lambda=(q-2,2^3,1^8) has (h,Ppos,Pany)=%s; m=21 margin=120-q; criterion kills q>=9" % (res,))

    print("=== Analytic regime q >= 2C+4 for C=12..25 ===")
    ns = check_analytic_regime(25)
    print("PASS: %d candidate shapes satisfy the doubling/involution criterion at q0=max(26,2s+2)" % ns)

    print("=== Finite range 26 <= q <= 2C+3, C=12..25 (restricted enumeration) ===")
    nA, nB, bad = check_finite_range(25)
    print("PASS: PartA(P_t>=11 with lambda_2>=t/2)=%d, PartB(candidate)=%d, bad=%d" % (nA, nB, len(bad)))
    assert not bad, bad[:5]

    print("=== Independent full-partition check for C=12..16 (Lemma L2 + bound) ===")
    nbig, bad2 = check_full_small_C(16)
    print("PASS: %d partitions with P_t>=11 checked exhaustively, bad=%d" % (nbig, len(bad2)))
    assert not bad2, bad2[:5]

    print("=== Small-depth frontier q=4..25, C=q..25 (prior theorem covers C<=q-1) ===")
    table = check_small_frontier()
    expected = {4:4, 5:4, 6:7, 7:7, 8:11, 9:10, 10:15, 11:13, 12:17, 13:16,
                14:19, 15:19, 16:20, 17:21, 18:22, 19:23, 20:24,
                21:25, 22:25, 23:25, 24:25, 25:25}
    assert table == expected, table
    print("PASS: certified horizon C_q (ell <= 2q + C_q) for q=4..25:")
    print("  " + ", ".join("%d:%d" % (q, table[q]) for q in range(4, 26)))
    print("  L_max(q)=2q+C_q: " + ", ".join("%d:%d" % (q, 2*q + table[q]) for q in range(6, 26)))

    print("=== ALL EXACT CHECKS PASSED (%d s) ===" % (int(time.time() - t0)))

if __name__ == '__main__':
    main()
