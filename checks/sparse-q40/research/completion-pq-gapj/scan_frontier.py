#!/usr/bin/env python3
"""Scan small-q sparse frontier beyond current bounds using exact fast B3."""
import sys
sys.path.insert(0,'research/completion-pq-gapj')
from fast_b3 import partitions, b3_counts
def scan(q, C):
    Delta=q+C
    neg=[]; cnt=0; worst=None
    for lam in partitions(Delta, q-1):
        cnt+=1
        h=len(lam); Ppos,Pany=b3_counts(lam,q)
        ms={max(20,h+1), max(20,h+1,Pany-Ppos+h+1)}
        for m in ms:
            B3=min(Pany,Ppos+m-1-h)
            margin=m*Delta-B3*(q+Delta)
            if worst is None or margin<worst[0]: worst=(margin,lam,m,B3,Ppos,Pany,h)
            if margin<0: neg.append((m,lam,margin))
    print(f"q={q} C={C} Delta={Delta} partitions={cnt} neg={len(neg)} worst={worst[:1]+worst[1:4] if worst else None}", flush=True)
    for x in neg[:5]: print("   ",x, flush=True)
for q in range(10,19):
    C0 = 14 if q<=11 else 19
    for C in range(C0, C0+6):
        scan(q,C)
