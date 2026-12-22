#!/usr/bin/env python3
import sys
sys.path.insert(0,'research/completion-pq-gapj')
from match_b3 import partitions, b_counts_and_match
from fast_b3 import b3_counts

def two_large_lemma(q, lam):
    vals = sorted(lam, reverse=True)
    large = [d for d in vals if d >= q-2]
    if len(large) != 2: return False
    rest = [d for d in vals if d < q-2]
    a2 = max(rest) if rest else 0
    return a2 < q-6

def scan(q, Cstart, Cmax):
    for C in range(Cstart, Cmax+1):
        Delta = q+C
        cnt=0; neg3=0; killed_sym=0; killed_match=0; unresolved=[]
        for lam in partitions(Delta, q-1):
            cnt+=1
            h=len(lam); Ppos,Pany=b3_counts(lam,q)
            ms={max(20,h+1), max(20,h+1,Pany-Ppos+h+1)}
            negs=[]
            for m in ms:
                B3=min(Pany,Ppos+m-1-h)
                margin=m*Delta-B3*(q+Delta)
                if margin<0: negs.append((m,B3,margin))
            if not negs: continue
            neg3+=len(negs)
            if two_large_lemma(q,lam):
                killed_sym+=len(negs); continue
            # compute B_match once
            Ppos2,Pany2,Bm,h2=b_counts_and_match(lam,q,max(ms))
            # check every negative m (use B_match margin; need for each m)
            allok=True
            for m,B3,margin in negs:
                Bm_m=min(Bm, Ppos+m-1-h)  # B_match <= min(Pany,Ppos+z) and <=Bm; use Bm
                # actually B_match is independent of m except z cap; recompute with z=m-1-h
                # Bm from m=max(ms) may include larger z; recompute exact for this m
                _,_,Bm_exact,_=b_counts_and_match(lam,q,m)
                if m*Delta - Bm_exact*(q+Delta) < 0:
                    allok=False; unresolved.append((m,lam,margin,Bm_exact))
            if allok: killed_match+=len(negs)
        print(f"q={q} C={C} partitions={cnt} neg3={neg3} sym={killed_sym} match={killed_match} unres={len(unresolved)}", flush=True)
        for x in unresolved[:10]: print("   UNRES", x, flush=True)
        if unresolved: break

for q,Cstart in [(10,17),(11,15),(12,19),(13,19),(14,22),(15,20),(16,25),(17,22),(18,22)]:
    scan(q, Cstart, Cstart+5)
