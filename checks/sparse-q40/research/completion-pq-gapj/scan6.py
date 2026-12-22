#!/usr/bin/env python3
import sys
sys.path.insert(0,'research/completion-pq-gapj')
from match_b3 import partitions, b_counts_and_match
from fast_b3 import b3_counts

def two_large_ok(q, m, lam):
    """Check if lambda is killed by the two-large-deficit Kunz lemma at this m.
    We test the two largest parts d1>=d2 (A=q-d1, B=q-d2), rest max a2.
    Conditions: a2 < min(q-2A-2, q-2B-2, q-A-B-2), and every forced solution
    (x,y) in [1,m-1]^2, x!=y, of (2x in {0,y}, 2y in {0,x}) has r=x+y mod m
    not in {0,x,y}. Then contradiction d_r >= q-A-B-2 > a2."""
    vals = sorted(lam, reverse=True)
    if len(vals) < 2: return False
    d1, d2 = vals[0], vals[1]
    A, B = q - d1, q - d2
    if A < 1 or B < 1: return False
    rest = vals[2:]
    a2 = rest[0] if rest else 0
    bound = min(q - 2*A - 2, q - 2*B - 2, q - A - B - 2)
    if not (a2 < bound): return False
    # self-pair forced targets: 2x in {0,y} etc.
    for x in range(1, m):
        for y in range(1, m):
            if x == y: continue
            if (2*x % m in (0, y)) and (2*y % m in (0, x)):
                r = (x + y) % m
                if r in (0, x, y):
                    return False
    return True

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
            allok=True
            for m,B3,margin in negs:
                if two_large_ok(q,m,lam): continue
                _,_,Bm,_=b_counts_and_match(lam,q,m)
                if m*Delta - Bm*(q+Delta) >= 0:
                    continue
                allok=False
                unresolved.append((m,lam,margin,Bm))
            if allok: killed_sym+=len(negs)  # counted as killed (sym or match)
        print(f"q={q} C={C} partitions={cnt} neg3={neg3} killed={neg3-len(unresolved)} unres={len(unresolved)}", flush=True)
        for x in unresolved[:10]: print("   UNRES", x, flush=True)
        if unresolved: break

if __name__ == '__main__':
    cases = [(14,25),(15,26),(16,27),(17,28),(18,29)]
    if len(sys.argv)>1:
        cases=[]
        for a in sys.argv[1:]:
            q,C=a.split(','); cases.append((int(q),int(C)))
    for q,C in cases:
        scan(q, C, C+3)
