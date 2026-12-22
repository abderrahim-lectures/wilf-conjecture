#!/usr/bin/env python3
"""Exact k=2 dominance-holding branch scan for sparse layers t=27,28,29.

For q >= 3t+2 the analytic argument in verify_large_q_uniform.py kills all
k=2 dominance-holding shapes: if closure holds, self-pair contradicts
A2>=2A1+3; if closure fails then |T|<=3, D<=m/2+3 and W>=q+7t>0.
Here we scan the remaining q=41..3t+1 exactly, using the rigorous bound
D<=m/2+|T| (m even), so only partitions with |T| above the margin threshold
can possibly have W<0; for those we compute exact pair counts and refined B4.
Exact Python integers only.
"""
import sys, time
from collections import Counter
from functools import lru_cache

def admissible(q, a, b, c):
    if c < 0 or c > q - 1:
        return False
    s0 = a + b - q
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a == q - 1 or b == q - 1):
        return False
    return True

def full_pairs(lam, q):
    mult = Counter(lam); supp = sorted(mult)
    pa = pp = 0; admocc = {c: 0 for c in supp}
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            any_ok = pos_ok = False
            for c in [0] + supp:
                if admissible(q, a, b, c):
                    any_ok = True
                    if c > 0:
                        pos_ok = True; admocc[c] += occ
            if any_ok: pa += occ
            if pos_ok: pp += occ
    zp = sum(min(mult[c], admocc[c]) for c in supp if admocc[c] > 0)
    return len(lam), pa, pp, zp

def partitions_with_big(R, maxp, minpart, need):
    # yield partitions (list nonincreasing) of R with parts <= maxp and >=need parts >= minpart
    cur = []
    def rec(rem, mx, big):
        if rem == 0:
            if big >= need:
                yield cur.copy()
            return
        if mx > rem: mx = rem
        # maximum additional big parts possible from remaining sum: floor(rem/minpart),
        # and also limited by mx if mx < minpart (then zero).
        if mx < minpart:
            maxadd = 0
        else:
            # each big part >= minpart; also each <= mx but count bound by rem//minpart
            maxadd = rem // minpart
        if big + maxadd < need:
            return
        for first in range(mx, 0, -1):
            cur.append(first)
            yield from rec(rem - first, first, big + (1 if first >= minpart else 0))
            cur.pop()
    yield from rec(R, maxp, 0)

def scan(t):
    n_checked = 0
    survivors = []
    for q in range(41, 3 * t + 2):
        Amax = (q + 1) // 2
        maxrest = (q - 2) // 2
        Delta = 2 * q + t
        for A1 in range(1, (q - 5) // 4 + 1):
            loA2 = max(2 * A1 + 3, (q - t + 4) // 3)
            for A2 in range(loA2, Amax + 1):
                R = t + A1 + A2
                if R < 0: continue
                # margin threshold: need |T| >= nmin to possibly fail D<=m/2+|T|
                # W >= 10(q+t) - n(3q+t) at m=20; positive kills.
                nmin = max(0, (10 * (q + t)) // (3 * q + t) + 1)
                if nmin == 0: nmin = 1
                # require n >= nmin so scan all partitions with big>=nmin
                for rest in partitions_with_big(R, maxrest, A2 - 1, nmin):
                    n_checked += 1
                    M = max(rest) if rest else 0
                    # If order-3 closure holds at this actual q, the shape cannot
                    # be realized (self-pair bound contradicts A2>=2A1+3);
                    # in particular it cannot produce a counterexample. Record only
                    # genuine closure-failing formal survivors.
                    if (q - A1 - A2 - 1 > M) and (q - 2 * A1 - 1 > M):
                        continue
                    h, pa, pp, zp = full_pairs([q - A1, q - A2] + rest, q)
                    z = min(pp, zp)
                    # m must be even and >= max(20,h+1)
                    m0 = max(20, h + 1)
                    if m0 % 2: m0 += 1
                    # B4(m)=min(pa, z+m-1-h); f(m)=m*Delta-B4*(q+Delta)
                    # minimum at m0 or kink m=pa-z+h+1 (rounded to even).
                    kink = pa - z + h + 1
                    cand = {m0}
                    for m in (kink - 4, kink - 3, kink - 2, kink - 1, kink, kink + 1, kink + 2, kink + 3, kink + 4):
                        if m >= m0 and m % 2 == 0:
                            cand.add(m)
                    best = None
                    for m in sorted(cand):
                        B4 = min(pa, z + m - 1 - h)
                        val = m * Delta - B4 * (q + Delta)  # rho=0 min
                        if best is None or val < best[0]:
                            best = (val, m, B4)
                    if best[0] < 0:
                        survivors.append((q, A1, A2, tuple(rest), (h, pa, pp, zp), best))
    return n_checked, survivors

if __name__ == '__main__':
    for t in map(int, sys.argv[1:] or ['27','28','29']):
        t0 = time.time()
        n, surv = scan(t)
        print(f"t={t}: checked {n} margin-unresolved k2-dh partitions; B4-negative survivors={len(surv)}; time={time.time()-t0:.2f}s")
        for s in surv:
            print("K2DH_SURV", s)
