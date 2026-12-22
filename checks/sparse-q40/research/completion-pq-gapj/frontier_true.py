#!/usr/bin/env python3
"""Exact frontier for q=10..18 using B3 critical margins, the per-m
two-large-deficit lemma, exact B_match, and the saved enumeration positives."""
import sys
sys.path.insert(0,'research/completion-pq-gapj')
from match_b3 import partitions, b_counts_and_match
from fast_b3 import b3_counts
from scan6 import two_large_ok

ENUM_POSITIVE = set()
def add(q, m, lam):
    ENUM_POSITIVE.add((q, m, tuple(sorted(lam, reverse=True))))

# Exact C++ enumeration results (enum_residuals, all any_neg=0):
add(10,20,(5,5,5,5,5,1))
add(11,20,(5,5,5,5,5)); add(11,21,(5,5,5,5,5))
add(11,21,(6,5,5,5,5)); add(11,21,(6,6,5,5,5)); add(11,21,(6,5,5,5,5,1))
add(11,28,(5,5,5,5,5,5))
add(13,21,(7,7,6,6,6)); add(13,28,(6,6,6,6,6,6))
add(15,21,(7,7,7,7,7)); add(15,21,(8,7,7,7,7)); add(15,21,(8,8,7,7,7))
add(17,21,(8,8,8,8,8)); add(17,21,(9,8,8,8,8)); add(17,21,(9,9,8,8,8))

def blocked(q, C):
    Delta = q + C
    unres = []
    for lam in partitions(Delta, q-1):
        h = len(lam); Ppos, Pany = b3_counts(lam, q)
        for m in {max(20,h+1), max(20,h+1,Pany-Ppos+h+1)}:
            B3 = min(Pany, Ppos + m - 1 - h)
            margin = m*Delta - B3*(q+Delta)
            if margin >= 0: continue
            if two_large_ok(q, m, lam): continue
            _,_,Bm,_ = b_counts_and_match(lam, q, m)
            if m*Delta - Bm*(q+Delta) >= 0: continue
            if (q, m, tuple(lam)) in ENUM_POSITIVE: continue
            unres.append((m, lam, margin, Bm))
    return unres

if __name__ == '__main__':
    for q in range(10,19):
        base = 13 if q <= 11 else 18
        C = base
        while True:
            C += 1
            unres = blocked(q, C)
            print(f"q={q} C={C} unres={len(unres)}", flush=True)
            if unres:
                for x in unres[:8]: print("   UNRES", x, flush=True)
                break
            if C > base + 12: break
        print(f"==> q={q}: proved |L| <= 2q+{C-1} = {2*q+C-1}; first blocked C={C}", flush=True)
