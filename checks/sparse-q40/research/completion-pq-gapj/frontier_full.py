#!/usr/bin/env python3
"""Exact frontier, checking every integer m>=max(20,h+1) with negative B3 margin."""
import sys
sys.path.insert(0,'research/completion-pq-gapj')
from match_b3 import partitions, b_counts_and_match
from fast_b3 import b3_counts
from scan6 import two_large_ok
from frontier_true import ENUM_POSITIVE

def blocked(q, C):
    Delta = q + C
    unres = []
    for lam in partitions(Delta, q-1):
        h = len(lam); Ppos, Pany = b3_counts(lam, q)
        mstart = max(20, h+1)
        # upper bound: if m*Delta >= Pany*(q+Delta), B3<=Pany gives margin>=0
        mhi = (Pany*(q+Delta))//Delta + 1
        for m in range(mstart, mhi+1):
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
                for x in unres[:10]: print("   UNRES", x, flush=True)
                break
            if C > base + 10: break
        print(f"==> q={q}: proved |L| <= 2q+{C-1} = {2*q+C-1}; first blocked C={C}", flush=True)
