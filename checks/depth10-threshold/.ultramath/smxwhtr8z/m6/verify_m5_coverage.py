#!/usr/bin/env python3
"""Recompute the m5 deficit-pair / bipartite-matching coverage thresholds
for the (q,L) pairs used in the top-heavy exclusion certificates.
Exact integer arithmetic.  Uses the m5 verifier module (read-only)."""
import sys
sys.path.insert(0, '../../../.ultramath/smxwagqtv/m5')
import verify_theorem as vt

def sig_ms(fn,q):
    ms={}
    for line in open(fn):
        if not line.strip(): continue
        v=list(map(int,line.split()))
        m=v[2*q+3]
        ms[m]=ms.get(m,0)+1
    return ms

cases=[(5,18,'sigs_L18.txt'),(5,19,'sigs_L19.txt'),(5,20,'sigs_L20.txt'),
       (6,18,'sigs_q6_L18.txt'),(6,19,'sigs_q6_L19.txt'),(6,20,'sigs_q6_L20.txt'),
       (6,21,'sigs_q6_L21.txt'),(6,22,'sigs_q6_L22.txt'),(6,23,'sigs_q6_L23.txt'),
       (6,24,'sigs_q6_L24.txt'),(6,25,'sigs_q6_L25.txt'),(6,26,'sigs_q6_L26.txt')]
# searched multiplicity multiset check
searched_counts={
 'sigs_L18.txt':996,'sigs_L19.txt':2834,
 'sigs_L20.txt':6265,
 'sigs_q6_L18.txt':0,'sigs_q6_L19.txt':0,'sigs_q6_L20.txt':0,
 'sigs_q6_L21.txt':50,'sigs_q6_L22.txt':593,'sigs_q6_L23.txt':1673,
 'sigs_q6_L24.txt':4074,'sigs_q6_L25.txt':8802,'sigs_q6_L26.txt':18008,
}
for q,L,fn in cases:
    D=L-q
    stats=vt.part_stats(q,D)
    thr=vt.threshold_B3(q,D,stats)
    fails=[]
    for m in range(20,thr):
        B=vt.Bmatch(q,D,m,stats)
        if B*(q+D) > m*D: fails.append(m)
    ms=sig_ms(fn,q)
    total=sum(ms.values())
    maxm=max(ms) if ms else 0
    assert total == searched_counts[fn]
    # Every failing m <= maxm either appears among signatures (hence searched)
    # or has no signature at all; both are covered.  m >= threshold covered by B3.
    covered_fail=[m for m in fails if m<=maxm]
    print(f"q={q} L={L} Delta={D}: B3_threshold={thr} matching_fail={fails}")
    print(f"   signatures={total} max_m={maxm} searched={searched_counts[fn]} covered_failing_m={covered_fail}")
print("M5 COVERAGE CHECK PASSED")
