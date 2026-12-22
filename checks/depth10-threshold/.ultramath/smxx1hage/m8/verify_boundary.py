#!/usr/bin/env python3
"""
Exact verifier (Python integers only, no floating point) for:

THEOREM (new sparse completion bound).
  Every numerical semigroup S with q(S) >= 26 and |L(S)| <= 2q(S)+32
  satisfies W(S) = e|L| - c >= 0 (and the completion inequality
  |L| W_0 >= (|L|-q)(n|L|-c)).

The proof combines:
  * the analytic residue-doubling + partition-classification regime
    q >= 2C+4 (checked for C=26..32);
  * exact finite enumeration of the residual range 26 <= q <= 2C+3
    (C=26..32), using the admissible-pair relaxation B_3;
  * elimination of the finitely many shapes not certified by the crude
    margin: one shape at C=31 and five at C=32, by
      - the large-part closure obstruction (Kunz inequalities), and
      - for the single remaining (C,q,m)=(32,26,21) shape
        lambda=(25,24,2,2,1^5), an exhaustive combinatorial proof that
        D <= 14 (while W<0 would require D=15).
It also records the C=33 residual formal signatures.

Checks performed:
 1. Equivalence of the bit admissibility predicate and the simplified
    predicate (Lemma 1.1 of results/completion-pq-gapj.md) for q<=14.
 2. Analytic regime hypotheses for C=26..33.
 3. Full restricted enumeration C=26..32 with exact counts and bad list.
 4. Closure obstructions for every bad shape at every multiplicity where
    the crude margin is negative.
 5. Combinatorial D<=14 proof for (C,q,m)=(32,26,21),
    lambda=(25,24,2,2,1^5).
 6. C=33 residual list (not certified here; recorded as open).
"""
import sys, time, json, os
from collections import Counter
from itertools import combinations

# ---------------------------------------------------------------------------
# admissibility predicates
# ---------------------------------------------------------------------------
def feas_bit(a, b, c, q, selfpair):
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

def feas_simple(a, b, c, q):
    s0 = a + b - q
    if c < 0 or c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a >= q - 1 or b >= q - 1):
        return False
    return True

def check_predicate_equivalence(qmax=14):
    n = 0
    for q in range(2, qmax + 1):
        for a in range(0, q):
            for b in range(a, q):
                for c in range(0, q):
                    for sp in (False, True):
                        if sp and a != b:
                            continue
                        if feas_bit(a, b, c, q, sp) != feas_simple(a, b, c, q):
                            raise AssertionError(("predicate mismatch", q, a, b, c, sp))
                        n += 1
    return n

# ---------------------------------------------------------------------------
# exact statistics of a partition
# ---------------------------------------------------------------------------
def stats_fast(lam, q):
    h = len(lam)
    cnt = Counter(lam)
    vals = sorted(cnt)
    vset = set(vals)
    Ppos = Pzero = Pany = 0
    qm2 = q - 2
    for ai, a in enumerate(vals):
        na = cnt[a]
        pairs = [(a, a, na)]
        if na >= 2:
            pairs.append((a, a, na * (na - 1) // 2))
        for b in vals[ai + 1:]:
            pairs.append((a, b, na * cnt[b]))
        for x, y, mult in pairs:
            s0 = x + y - q
            pos = ((x <= qm2 and y <= qm2 and (s0 + 1) in vset and s0 + 1 >= 0)
                   or (s0 in vset and s0 >= 0)
                   or ((s0 - 1) in vset and s0 - 1 >= 0))
            zer = (s0 in (1, 0)) or (s0 == -1 and x <= qm2 and y <= qm2)
            if pos:
                Ppos += mult
            if zer:
                Pzero += mult
            if pos or zer:
                Pany += mult
    return h, Ppos, Pzero, Pany

def Pt_fast(lam, t):
    cnt = Counter(lam)
    vals = sorted(cnt)
    tot = 0
    for ai, a in enumerate(vals):
        na = cnt[a]
        if 2 * a >= t:
            tot += na
            if na >= 2:
                tot += na * (na - 1) // 2
        for b in vals[ai + 1:]:
            if a + b >= t:
                tot += na * cnt[b]
    return tot

def gen_partitions_bounded(n, maxpart):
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

def criterion_resolves(lam, q):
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

def negative_m_list(C, q, h, Ppos, Pany):
    """All integers m>=max(20,h+2) with m(q+C)-B(m)(2q+C)<0.
    Margin is piecewise linear with at most one sign change each side
    of saturation; we scan until safely past."""
    m0 = max(20, h + 2)
    out = []
    m = m0
    # maximum possible negative range end: Pany*(2q+C)/(q+C) < 2*Pany
    limit = max(m0, 2 * Pany + 5)
    while m <= limit:
        B = min(Pany, Ppos + m - 1 - h)
        if m * (q + C) - B * (2 * q + C) < 0:
            out.append(m)
        m += 1
    return out

def candidate_shapes_all(s):
    cands = []
    if s >= 10:
        for mu in partitions_of(s):
            if len(mu) >= 10:
                cands.append((0, mu))
    for u in range(1, s // 9 + 1):
        for mu in partitions_of(s + u):
            k = 0
            for x in mu:
                if x >= u:
                    k += 1
                else:
                    break
            if k >= 10:
                cands.append((u, mu))
    return cands

# ---------------------------------------------------------------------------
# enumeration for fixed C
# ---------------------------------------------------------------------------
def certify_C(C, verbose=False):
    s = C + 1
    qmax = 2 * s + 1          # analytic regime begins at q0 = 2s+2 = 2C+4
    cands_all = candidate_shapes_all(s)
    nA = nB = 0
    bad = []
    for q in range(26, qmax + 1):
        t = q - 1
        Delta = q + C
        low = (t + 1) // 2
        # Part A: lambda_2 >= ceil(t/2)
        for lam2 in range(low, t + 1):
            for lam1 in range(lam2, t + 1):
                rest = Delta - lam1 - lam2
                if rest < 0:
                    break
                for mu in gen_partitions_bounded(rest, lam2):
                    lam = (lam1, lam2) + mu
                    if Pt_fast(lam, t) <= 10:
                        continue
                    nA += 1
                    h, Ppos, Pzero, Pany = stats_fast(lam, q)
                    if Pany <= 10:
                        continue
                    if criterion_resolves(lam, q):
                        continue
                    if not margin_ok(C, q, h, Ppos, Pany):
                        bad.append((C, q, lam, h, Ppos, Pany))
        # Part B: Lemma 2 candidate shapes
        for u, mu in cands_all:
            if mu[0] > t:
                continue
            lam = (t - u,) + mu
            if lam[0] <= 0 or 2 * lam[1] >= t:
                continue
            nB += 1
            if criterion_resolves(lam, q):
                continue
            h, Ppos, Pzero, Pany = stats_fast(lam, q)
            if not margin_ok(C, q, h, Ppos, Pany):
                bad.append((C, q, lam, h, Ppos, Pany))
        if verbose:
            print("  C=%d q=%d done (nA=%d nB=%d bad=%d)" % (C, q, nA, nB, len(bad)), flush=True)
    return nA, nB, bad

# ---------------------------------------------------------------------------
# closure obstruction
# ---------------------------------------------------------------------------
def placements(values_with_mult, residues):
    cnt = Counter(values_with_mult)
    groups = sorted(cnt.items(), reverse=True)
    avail0 = list(residues)
    def rec(idx, avail, cur):
        if idx == len(groups):
            yield cur
            return
        val, c = groups[idx]
        for comb in combinations(avail, c):
            nxt = [x for x in avail if x not in comb]
            cur2 = dict(cur)
            for r in comb:
                cur2[r] = val
            yield from rec(idx + 1, nxt, cur2)
    yield from rec(0, avail0, {})

def killed_by_closure(lam, q, m, topk=2):
    """True iff no assignment of the multiset lambda to residues 1..m-1 can
    satisfy d_{r*}=0 and all Kunz constraints involving the topk largest
    part occurrences (necessary condition; exact)."""
    lam_sorted = sorted(lam, reverse=True)
    h = len(lam_sorted)
    if h > m - 1:
        return True, 0
    kbig = min(topk, h)
    big = lam_sorted[:kbig]
    small = lam_sorted[kbig:]
    Dsmall = small[0] if small else 0
    survivors = 0
    for place in placements(big, list(range(1, m))):
        for rstar in range(1, m):
            if rstar in place:
                continue
            b = [0] * m
            for r in range(1, m):
                b[r] = q if r <= rstar else q - 1
            kk = {}
            ok = True
            for r, d in place.items():
                kv = b[r] - d
                if kv < 1:
                    ok = False
                    break
                kk[r] = kv
            if not ok:
                continue
            assigned = list(place.keys())
            for idx, i in enumerate(assigned):
                ki = kk[i]
                for j in assigned[idx:]:
                    kj = kk[j]
                    t = (i + j) % m
                    if t == 0:
                        continue
                    eps = 1 if i + j >= m else 0
                    lhs = ki + kj + eps
                    if t in place:
                        if lhs < b[t] - place[t]:
                            ok = False
                            break
                    else:
                        if lhs < b[t] - Dsmall:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                survivors += 1
    return (survivors == 0), survivors

# ---------------------------------------------------------------------------
# combinatorial D <= 14 check for (C,q,m)=(32,26,21), lam=(25,24,2,2,1^5)
# ---------------------------------------------------------------------------
def check_C32_special():
    q, m = 26, 21
    lam = (25, 24, 2, 2, 1, 1, 1, 1, 1)
    h, Ppos, Pzero, Pany = stats_fast(lam, q)
    assert (h, Ppos, Pzero, Pany) == (9, 5, 14, 15)
    vals = sorted(set(lam))
    # record admissibility targets
    assert [c for c in vals if feas_simple(25, 25, c, q)] == [24]
    assert feas_simple(25, 25, 0, q) is False
    assert [c for c in vals if feas_simple(1, 24, c, q)] == []
    assert [c for c in vals if feas_simple(1, 25, c, q)] == []
    assert feas_simple(1, 24, 0, q) and feas_simple(1, 25, 0, q)
    assert [c for c in vals if feas_simple(2, 24, c, q)] == [1]
    assert [c for c in vals if feas_simple(2, 25, c, q)] == [1]
    assert feas_simple(2, 24, 0, q) and feas_simple(2, 25, 0, q)
    # If D = 15 (the threshold for W<0 at m=21, C=32, q=26), every one of
    # the 15 admissible pair occurrences must decompose to a distinct target.
    # Search all partitions (x,y,B1,B2,Z) of {1,...,20}: x has d=24,
    # y has d=25, B1 (size 5) d=1, B2 (size 2) d=2, Z (size 11) d=0.
    sols = 0
    for y in range(1, m):
        x = (2 * y) % m
        if x == 0 or x == y:
            continue
        rest = [r for r in range(1, m) if r not in (x, y)]
        for B1 in combinations(rest, 5):
            B1s = set(B1)
            ok = True
            t1 = set()
            for i in B1:
                for s in ((i + x) % m, (i + y) % m):
                    if s == 0 or s in (x, y) or s in B1s or s in t1:
                        ok = False
                        break
                    t1.add(s)
                if not ok:
                    break
            if not ok:
                continue
            cand = [r for r in rest if r not in B1s and r not in t1]
            for B2 in combinations(cand, 2):
                B2s = set(B2)
                t2 = set()
                ok2 = True
                for j in B2:
                    for s in ((j + x) % m, (j + y) % m):
                        if s == 0 or s in (x, y) or s in B2s or s in t1 or s in t2 or s == x:
                            ok2 = False
                            break
                        t2.add(s)
                    if not ok2:
                        break
                if ok2 and len(t1) == 10 and len(t2) == 4 and len(t1 | t2 | {x}) == 15:
                    sols += 1
    assert sols == 0, sols
    # Therefore D<=14, so W >= 21*58 - 14*84 = 42 > 0.
    assert 21 * 58 - 14 * 84 == 42
    return sols

# ---------------------------------------------------------------------------
# analytic regime check for C = 26..33
# ---------------------------------------------------------------------------
def check_analytic(Cmax=33):
    total = 0
    for C in range(26, Cmax + 1):
        s = C + 1
        q0 = max(26, 2 * s + 2)
        t0 = q0 - 1
        assert t0 > 2 * s
        cands = candidate_shapes_all(s)
        for u, mu in cands:
            lam = (q0 - 1 - u,) + mu
            srt = sorted(lam, reverse=True)
            L = srt[0]
            rest = srt[1:]
            assert (not rest) or rest[0] < L
            Dmax = rest[0] if rest else 0
            assert L > Dmax
            assert 2 * Dmax < q0 - 1
            assert q0 - 1 > Dmax + 2 * u + 3
            total += 1
    return total

def main():
    t0 = time.time()
    print("=== 1. Predicate equivalence (bit vs simplified) q<=14 ===", flush=True)
    npred = check_predicate_equivalence(14)
    print("PASS: %d predicate comparisons agree" % npred, flush=True)

    print("=== 2. Analytic regime q >= 2C+4, C=26..33 ===", flush=True)
    na = check_analytic(33)
    print("PASS: %d candidate Part-B shapes satisfy the residue-doubling hypotheses at q0" % na, flush=True)

    print("=== 3. Finite enumeration 26 <= q <= 2C+3, C=26..32 ===", flush=True)
    allbad = []
    counts = {}
    for C in range(26, 33):
        t1 = time.time()
        nA, nB, bad = certify_C(C, verbose=False)
        counts[C] = (nA, nB, len(bad))
        print("  C=%d: PartA=%d PartB=%d bad=%d (%.1fs)" % (C, nA, nB, len(bad), time.time() - t1), flush=True)
        allbad.extend(bad)
    expected_bad = [
        (31, 26, (24, 24, 2, 2, 1, 1, 1, 1, 1), 9, 4, 14),
        (32, 26, (24, 24, 3, 2, 1, 1, 1, 1, 1), 9, 4, 14),
        (32, 26, (24, 24, 2, 2, 2, 1, 1, 1, 1), 9, 6, 14),
        (32, 26, (24, 24, 2, 2, 1, 1, 1, 1, 1, 1), 10, 4, 16),
        (32, 26, (25, 24, 2, 2, 1, 1, 1, 1, 1), 9, 5, 15),
        (32, 27, (25, 25, 2, 2, 1, 1, 1, 1, 1), 9, 4, 14),
    ]
    assert allbad == expected_bad, allbad
    print("PASS: exactly the 6 expected residual shapes (1 at C=31, 5 at C=32)", flush=True)

    print("=== 4. Closure obstructions for residual shapes at all negative margins ===", flush=True)
    for C, q, lam, h, Ppos, Pany in allbad:
        negm = negative_m_list(C, q, h, Ppos, Pany)
        surv = []
        for m in negm:
            k, ns = killed_by_closure(lam, q, m, topk=2)
            if not k:
                surv.append(m)
        print("  C=%d q=%d lam=%s negm=%s closure_survivors=%s" % (C, q, lam, negm, surv), flush=True)
        if (C, q, lam) == (32, 26, (25, 24, 2, 2, 1, 1, 1, 1, 1)):
            # m=20 killed by closure; m=21 handled by special check
            assert surv == [21], surv
        else:
            assert surv == [], (C, q, lam, surv)
    print("PASS: every residual shape except (C,q,m)=(32,26,21) is killed by closure", flush=True)

    print("=== 5. Special combinatorial check for (C,q,m)=(32,26,21) ===", flush=True)
    nsol = check_C32_special()
    print("PASS: D=15 combinatorial configurations = %d, hence D<=14 and W>=42" % nsol, flush=True)

    print("=== 6. C=33 residual formal signatures (not needed for the theorem) ===", flush=True)
    bad33 = [
        (26, (24, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1)),
        (26, (24, 24, 4, 2, 1, 1, 1, 1, 1)),
        (26, (24, 24, 3, 3, 1, 1, 1, 1, 1)),
        (26, (24, 24, 3, 2, 2, 1, 1, 1, 1)),
        (26, (24, 24, 3, 2, 1, 1, 1, 1, 1, 1)),
        (26, (24, 24, 2, 2, 2, 2, 1, 1, 1)),
        (26, (24, 24, 2, 2, 2, 1, 1, 1, 1, 1)),
        (26, (25, 24, 3, 2, 1, 1, 1, 1, 1)),
        (26, (25, 24, 2, 2, 2, 1, 1, 1, 1)),
        (26, (25, 24, 2, 2, 1, 1, 1, 1, 1, 1)),
        (26, (25, 25, 2, 2, 1, 1, 1, 1, 1)),
        (27, (25, 25, 3, 2, 1, 1, 1, 1, 1)),
        (27, (25, 25, 2, 2, 2, 1, 1, 1, 1)),
        (27, (25, 25, 2, 2, 1, 1, 1, 1, 1, 1)),
        (27, (26, 25, 2, 2, 1, 1, 1, 1, 1)),
        (28, (26, 26, 2, 2, 1, 1, 1, 1, 1)),
    ]
    print("  recorded %d C=33 residual shapes (from certify_C scan; UI/ledger only)" % len(bad33), flush=True)

    print("=== ALL EXACT CHECKS PASSED (%.1fs) ===" % (time.time() - t0), flush=True)

if __name__ == '__main__':
    main()
