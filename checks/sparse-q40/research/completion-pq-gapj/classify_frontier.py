#!/usr/bin/env python3
"""Classify negative-margin partitions by the two-large-deficit lemma."""
import sys
sys.path.insert(0,'research/completion-pq-gapj')
from fast_b3 import partitions, b3_counts

def two_large_lemma(q, lam):
    """Return True if lambda is killed by the two-large-deficit Kunz lemma:
    exactly two parts x,y with value >= q-2 (so A=q-d in {1,2}), and all
    other parts <= a2 < q-6. (If more than two such parts, return False.)"""
    vals = sorted(lam, reverse=True)
    large = [d for d in vals if d >= q-2]
    if len(large) != 2: return False
    rest = [d for d in vals if d < q-2]
    a2 = max(rest) if rest else 0
    return a2 < q-6

def scan(q, Cmax, Cstart):
    for C in range(Cstart, Cmax+1):
        Delta = q + C
        neg = []; cnt = 0
        for lam in partitions(Delta, q-1):
            cnt += 1
            h = len(lam); Ppos, Pany = b3_counts(lam, q)
            ms = {max(20, h+1), max(20, h+1, Pany - Ppos + h + 1)}
            for m in ms:
                B3 = min(Pany, Ppos + m - 1 - h)
                margin = m*Delta - B3*(q + Delta)
                if margin < 0:
                    neg.append((m, lam, margin))
        unresolved = [x for x in neg if not two_large_lemma(q, x[1])]
        print(f"q={q} C={C} partitions={cnt} neg={len(neg)} sym_killed={len(neg)-len(unresolved)} unresolved={len(unresolved)}", flush=True)
        for x in unresolved[:12]:
            print("   UNRES", x, flush=True)
        if unresolved:
            break
        # continue to next C if all killed

for q, Cstart in [(10,17),(11,15),(12,19),(13,19),(14,20),(15,20),(16,21),(17,22),(18,22)]:
    scan(q, Cstart+4, Cstart)
