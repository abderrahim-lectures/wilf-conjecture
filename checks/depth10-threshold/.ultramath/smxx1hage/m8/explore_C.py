#!/usr/bin/env python3
"""Explore the crude-margin + residue-doubling certification at C >= 26.

Exact integer arithmetic only.  Reuses the mathematical setup of
.ultramath/smxwy35aq/m5/.ultramath/smxwy35aq/m5/verify_completion_q26.py
but uses the simplified admissibility predicate (Lemma 1.1 of
results/completion-pq-gapj.md), itself checked against the bit predicate.
"""
import sys, time
from functools import lru_cache
from collections import Counter

# ---------------------------------------------------------------------------
# admissibility: simplified predicate, Lemma 1.1 of completion-pq-gapj.md
#   a,b,c in [0,q-1], c=0 denotes zero-deficit target
#   s0=a+b-q; admissible iff c in {s0-1,s0,s0+1}, c>=0,
#   and if c=s0+1 then a,b <= q-2.
# ---------------------------------------------------------------------------
@lru_cache(maxsize=None)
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

def check_predicate_equivalence(qmax=16):
    n = 0
    for q in range(2, qmax + 1):
        for a in range(0, q):
            for b in range(a, q):
                for c in range(0, q):
                    for sp in (False, True):
                        # only meaningful selfpair when a==b
                        if sp and a != b:
                            continue
                        x = feas_bit(a, b, c, q, sp)
                        y = feas_simple(a, b, c, q)
                        if x != y:
                            raise AssertionError(("predicate mismatch", q, a, b, c, sp, x, y))
                        n += 1
    return n

def stats(lam, q):
    """(h, P_pos, P_zero, P_any) using the simplified predicate."""
    h = len(lam)
    cnt = Counter(lam)
    vals = sorted(cnt)
    Ppos = Pzero = Pany = 0
    for ai, a in enumerate(vals):
        na = cnt[a]
        pairs = []
        # self pair i=j (one per occurrence), and equal value distinct pairs
        pairs.append((a, a, na))
        if na >= 2:
            pairs.append((a, a, na * (na - 1) // 2))
        for b in vals[ai + 1:]:
            pairs.append((a, b, na * cnt[b]))
        for x, y, mult in pairs:
            pos = False
            for c in vals:
                if feas_simple(x, y, c, q):
                    pos = True
                    break
            zer = feas_simple(x, y, 0, q)
            if pos:
                Ppos += mult
            if zer:
                Pzero += mult
            if pos or zer:
                Pany += mult
    return h, Ppos, Pzero, Pany

def Pt(lam, t):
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

def candidate_shapes(s, t):
    """Lemma 2 Part B shapes: (u, mu) with lam=(t-u,)+mu, lam_2<t/2,
    k=#{x>=u}>=10 (u=0: len>=10), (k-1)u<=s."""
    cands = []
    if s >= 10:
        for mu in gen_partitions_bounded(s, t):
            if len(mu) >= 10:
                cands.append((0, mu))
    for u in range(1, s // 9 + 1):
        for mu in gen_partitions_bounded(s + u, t):
            if sum(1 for x in mu if x >= u) >= 10:
                cands.append((u, mu))
    return cands

def check_C(C, qmin=26, qmax=None, verbose=True):
    """Enumerate Part A and Part B for fixed C over qmin..qmax, collect bad."""
    s = C + 1
    if qmax is None:
        qmax = 2 * s + 1  # analytic regime starts at 2s+2
    nA = nB = 0
    bad = []
    for q in range(qmin, qmax + 1):
        t = q - 1
        Delta = q + C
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
                    nA += 1
                    h, Ppos, Pzero, Pany = stats(lam, q)
                    if Pany <= 10:
                        continue
                    if criterion_resolves(lam, q):
                        continue
                    if not margin_ok(C, q, h, Ppos, Pany):
                        bad.append(('A', C, q, lam, h, Ppos, Pany))
        # Part B
        for u, mu in candidate_shapes(s, t):
            lam = (t - u,) + mu
            if lam[0] <= 0:
                continue
            if len(lam) > 1 and 2 * lam[1] >= t:
                continue
            if any(x > t for x in lam):
                continue
            nB += 1
            if criterion_resolves(lam, q):
                continue
            h, Ppos, Pzero, Pany = stats(lam, q)
            if not margin_ok(C, q, h, Ppos, Pany):
                bad.append(('B', C, q, lam, h, Ppos, Pany))
        if verbose:
            print("C=%d q=%d done: nA=%d nB=%d bad=%d" % (C, q, nA, nB, len(bad)), flush=True)
    return nA, nB, bad

if __name__ == '__main__':
    t0 = time.time()
    n = check_predicate_equivalence(14)
    print("predicate equivalence checks:", n, flush=True)
    Cs = [int(x) for x in sys.argv[1:]] or [26]
    for C in Cs:
        nA, nB, bad = check_C(C)
        print("=== C=%d: nA=%d nB=%d bad=%d" % (C, nA, nB, len(bad)))
        for b in bad[:50]:
            print("   BAD", b)
    print("elapsed %.1fs" % (time.time() - t0))
