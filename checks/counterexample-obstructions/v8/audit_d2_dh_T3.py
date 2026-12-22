#!/usr/bin/env python3
"""Exact repair audit for the k=2/3 dominance-holding |T|<=3 subcases of
sparse layers t=18..25 (extension of m7 boundary repair to d2 layers).

Checks, for t=18..25:
  (1) boundary R_s>=q-1 => q<=4t+1; |T|=3 has P_T<=1;
  (2) m>=22: max q where crude D<=m/2+4 may be needed is <= max(4t+1,99),
      and 7t - q > 0, so W >= 7t-q > 0;
  (3) m=20: exact B3 check over all k=3 boundary |T|=2 partitions,
      plus all |T|=3 cases with q<=max(4t+1,99): either Wbound>=0 or
      order-3 closure hypotheses hold (forcing 3|m, impossible for m=20).
Exact Python integers only.
"""
import sys
sys.path.insert(0, '.ultramath/smxxj5jxq/m7')
from classify_t8 import partitions, pair_counts

def P_T_occ(T, q):
    return sum(1 for i in range(len(T)) for j in range(i, len(T))
               if T[i] + T[j] >= q - 1)

def main():
    bnd_t3_count=0
    t2_m20_part=0; t3_m20_part=0; t3_m20_neg=0; t3_m20_cl=0
    for t in range(18,26):
        # (1) boundary |T|=3: P_T<=1
        for q in range(41, 4*t+2):
            for A1 in range(1, (q-5)//4+1):
                for A2 in range(2*A1+3, (q+1)//2+1):
                    R_s=A1+A2+t
                    if R_s < q-1: continue
                    tau=A2-1; hi=q-A2
                    for b in range(tau, min(hi,R_s)+1):
                        for c in range(b, min(hi,R_s-b)+1):
                            for d in range(c, min(hi,R_s-b-c)+1):
                                assert P_T_occ((b,c,d), q) <= 1, (t,q,A1,A2,b,c,d)
                                bnd_t3_count+=1
        # (2) analytic margin maxQ
        Q=max(4*t+1, 99)
        assert 7*t - Q > 0, (t,Q)
        # (3a) m=20 boundary k=3 |T|=2 B3 check
        for q in range(41, 4*t+2):
            Delta=2*q+t
            for A1 in range(1,(q-5)//4+1):
                for A2 in range(2*A1+3,(q+1)//2+1):
                    R_s=A1+A2+t
                    if R_s < q-1: continue
                    tau=A2-1; hi=q-A2; thresh=q//2
                    for b in range(tau, min(hi,R_s)+1):
                        for c in range(b, min(hi,R_s-b)+1):
                            # exactly one >= threshold (k=3), and P_T=2 requires b+c>=q-1
                            if not (2*b < q-1 and 2*c >= q-1): continue
                            if b+c < q-1: continue
                            rem=R_s-b-c
                            for rest in partitions(rem, tau-1):
                                h=4+len(rest)
                                if h+1>20: continue
                                lam=[q-A1,q-A2,c,b]+list(rest)
                                h2,pa,pp=pair_counts(lam,q)
                                B3=min(pa,pp+19-h)
                                W=20*Delta-B3*(q+Delta)
                                assert W>=0, (t,q,A1,A2,b,c,rest,W)
                                t2_m20_part+=1
        # (3b) m=20 |T|=3 all reduced cases
        for q in range(41, max(4*t+2,100)):
            Delta=2*q+t
            for A1 in range(1,(q-5)//4+1):
                for A2 in range(2*A1+3,(q+1)//2+1):
                    R_s=A1+A2+t
                    tau=A2-1
                    if 3*tau > R_s: continue
                    if not (R_s>=q-1 or q<=2*R_s+1): continue
                    for b in range(tau,R_s+1):
                        if 3*b>R_s: break
                        for c in range(b,R_s-b+1):
                            for d in range(c,R_s-b-c+1):
                                rem=R_s-b-c-d
                                for rest in partitions(rem, tau-1):
                                    h=5+len(rest)
                                    if h+1>20: continue
                                    lam=[q-A1,q-A2,d,c,b]+list(rest)
                                    h2,pa,pp=pair_counts(lam,q)
                                    B3=min(pa,pp+19-h)
                                    W=20*Delta-B3*(q+Delta)
                                    if W<0:
                                        # order-3 closure must apply, forcing 3|m
                                        M=max([d,c,b]+list(rest))
                                        oc=(q-A1-A2-1>M and q-2*A1-1>M)
                                        assert oc, (t,q,A1,A2,b,c,d,rest,W,M)
                                        t3_m20_neg+=1; t3_m20_cl+=1
                                    t3_m20_part+=1
        print(f"t={t}: boundary_T3={bnd_t3_count} m20_T2_part={t2_m20_part} "
              f"m20_T3_part={t3_m20_part} m20_T3_neg={t3_m20_neg} closure_killed={t3_m20_cl}")
    print(f"TOTAL boundary T3 tuples={bnd_t3_count}; m20 T2 partitions={t2_m20_part}; "
          f"m20 T3 partitions={t3_m20_part}; negative B3={t3_m20_neg} all order3-closure killed")
    print("ALL D2 DOMINANCE-HOLDING T<=3 REPAIR CHECKS PASSED")
    return 0

if __name__=='__main__':
    raise SystemExit(main())
