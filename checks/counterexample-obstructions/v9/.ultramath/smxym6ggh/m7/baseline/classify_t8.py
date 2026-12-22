#!/usr/bin/env python3
"""Exact re-derivation of the t=8 sparse-layer classification (Delta = 2q+8).

All arithmetic is Python int / fractions.Fraction.  No floating point.
Reproduction from this directory:  python3 classify_t8.py
"""
from fractions import Fraction
from collections import Counter
import sys

def partitions(n, maxp=None):
    if maxp is None or maxp > n:
        maxp = n
    if n == 0:
        yield []
        return
    for first in range(min(maxp, n), 0, -1):
        for rest in partitions(n - first, first):
            yield [first] + rest

def admissible(q, a, b, c):
    """Sound value-level admissibility criterion for a source pair (a,b) to
    decompose to target value c (derived from delta-bit equality)."""
    if c < 0 or c > q - 1:
        return False
    s0 = a + b - q
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a == q - 1 or b == q - 1):
        return False
    return True

def original_pair_ok(q, a, b, c, selfpair):
    """Direct delta-bit definition (existential over delta bits and eps)."""
    for da in (0, 1):
        if a == q - 1 and da != 0:
            continue
        for db in (0, 1):
            if selfpair and db != da:
                continue
            if b == q - 1 and db != 0:
                continue
            for dc in (0, 1):
                if c == q - 1 and dc != 0:
                    continue
                for eps in (0, 1):
                    if a + b - c - q != eps + dc - da - db:
                        continue
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False

def pair_counts(lam, q):
    """(h, P_any, P_pos) for positive deficit partition lam."""
    mult = Counter(lam)
    supp = sorted(mult)
    Pany = Ppos = 0
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            any_ok = pos_ok = False
            for c in [0] + supp:
                if admissible(q, a, b, c):
                    any_ok = True
                    if c > 0:
                        pos_ok = True
            if any_ok:
                Pany += occ
            if pos_ok:
                Ppos += occ
    return len(lam), Pany, Ppos

def pair_counts_fast(lam, q, masks):
    mult = Counter(lam)
    supp = sorted(mult)
    supp_mask = 1
    for a in supp:
        supp_mask |= 1 << a
    pos_mask = supp_mask & ~1
    Pany = Ppos = 0
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            mk = masks[(a, b)]
            if mk & supp_mask:
                Pany += occ
            if mk & pos_mask:
                Ppos += occ
    return len(lam), Pany, Ppos

def allowed_m_list(q, Delta, h, Pany, Ppos, mmax=60):
    out = []
    for m in range(max(20, h + 1), mmax + 1):
        B3 = min(Pany, Ppos + m - 1 - h)
        if B3 > 0 and m * Delta < B3 * (q + Delta):
            out.append(m)
    return out

def classify_eventual(t=8, qref=1000, A1max=7):
    surv = {}
    for A1 in range(1, A1max + 1):
        for A2 in range(A1, 2 * A1 + 3):
            R = t + A1 + A2
            for rest in partitions(R):
                lam = [qref - A1, qref - A2] + rest
                h, pa, pp = pair_counts(lam, qref)
                msat = h + 1 + pa - pp
                bmax = max(rest) if rest else 0
                q0 = max(41, 2 * bmax + 2)
                if msat <= 20:
                    coef = 40 - 3 * pa
                    const = (20 - pa) * t
                else:
                    coef = 2 * (h + 1 - pp) - pa
                    const = (h + 1 - pp) * t
                # survivor for some q >= q0 iff min over q>=q0 of coef*q+const < 0
                if coef < 0:
                    is_surv = True
                elif coef == 0:
                    is_surv = const < 0
                else:
                    is_surv = (coef * q0 + const < 0)
                if is_surv:
                    surv[(A1, A2, tuple(rest))] = (h, pa, pp, msat, coef, const, q0)
    return surv

if __name__ == '__main__':
    surv = classify_eventual(8, 1000, 7)
    print("number of eventual survivors (A1<=7):", len(surv))
    for key in sorted(surv):
        A1, A2, rest = key
        h, pa, pp, msat, coef, const, q0 = surv[key]
        print(f"A1={A1} A2={A2} rest={rest} h={h} Pany={pa} Ppos={pp} msat={msat} coef={coef} const={const} q0={q0}")
