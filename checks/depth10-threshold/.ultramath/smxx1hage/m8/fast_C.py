#!/usr/bin/env python3
"""Fast exact exploration of C = |L|-2q via crude margin + doubling criterion."""
import sys, time
from collections import Counter

def stats_fast(lam, q):
    """(h, P_pos, P_zero, P_any) with simplified admissibility (Lemma 1.1)."""
    h = len(lam)
    cnt = Counter(lam)
    vals = sorted(cnt)
    vset = set(vals)
    Ppos = Pzero = Pany = 0
    qm1 = q - 1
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
            pos = False
            # candidate positive targets
            if x <= qm2 and y <= qm2 and (s0 + 1) in vset and s0 + 1 >= 0:
                pos = True
            elif s0 in vset and s0 >= 0:
                pos = True
            elif (s0 - 1) in vset and s0 - 1 >= 0:
                pos = True
            # zero target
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

def candidate_shapes_all(s):
    """Precompute Lemma-2 Part B shapes for a given s=C+1."""
    cands = []
    if s >= 10:
        for mu in partitions_of(s):
            if len(mu) >= 10:
                cands.append((0, mu))
    for u in range(1, s // 9 + 1):
        for mu in partitions_of(s + u):
            # mu sorted nonincreasing
            k = 0
            for x in mu:
                if x >= u:
                    k += 1
                else:
                    break
            if k >= 10:
                cands.append((u, mu))
    return cands

def check_C(C, qmin=26, qmax=None, verbose=True, collect_limit=200):
    s = C + 1
    if qmax is None:
        qmax = 2 * s + 1  # analytic regime q >= 2s+2
    cands_all = candidate_shapes_all(s)
    nA = nB = 0
    bad = []
    for q in range(qmin, qmax + 1):
        t = q - 1
        Delta = q + C
        low = (t + 1) // 2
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
                        if len(bad) < collect_limit:
                            bad.append(('A', C, q, lam, h, Ppos, Pany))
                        else:
                            bad.append(None)
        for u, mu in cands_all:
            if mu[0] > t:
                continue
            lam = (t - u,) + mu
            if lam[0] <= 0:
                continue
            if 2 * lam[1] >= t:
                continue
            nB += 1
            if criterion_resolves(lam, q):
                continue
            h, Ppos, Pzero, Pany = stats_fast(lam, q)
            if not margin_ok(C, q, h, Ppos, Pany):
                if len(bad) < collect_limit:
                    bad.append(('B', C, q, lam, h, Ppos, Pany))
                else:
                    bad.append(None)
        if verbose:
            print("C=%d q=%d done: nA=%d nB=%d bad=%d" % (C, q, nA, nB, len(bad)), flush=True)
    return nA, nB, bad

if __name__ == '__main__':
    t0 = time.time()
    Cs = [int(x) for x in sys.argv[1:]] or [26]
    for C in Cs:
        nA, nB, bad = check_C(C)
        print("=== C=%d: nA=%d nB=%d bad=%d" % (C, nA, nB, len(bad)))
        for b in bad[:100]:
            print("   BAD", b)
    print("elapsed %.1fs" % (time.time() - t0))
