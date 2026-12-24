#!/usr/bin/env python3
"""Scan all numerical semigroups of genus <= G for the completion-region statistics
and cross-domain candidate inequalities. Exact integer arithmetic."""
import sys
from fractions import Fraction
from genus_tree import enumerate_by_genus

def main(G=18):
    by, total = enumerate_by_genus(G, verbose=False)
    nS = 0
    comp = 0        # n|L| < c
    Wneg = 0
    W0neg = 0
    comp_W0neg = 0
    topheavymiss = 0
    rows = []
    for g in range(G+1):
        for S in by[g]:
            nS += 1
            Gamma = S.c - S.n * S.L_size
            in_comp = Gamma > 0
            if in_comp:
                comp += 1
                rows.append((Gamma, S.q, S.m, S.c, S.e, S.n, S.p_q, S.L_size, S.d, S.d_q, S.W0, S.W))
            if S.W < 0: Wneg += 1
            if S.W0 < 0: W0neg += 1
            if in_comp and S.W0 < 0: comp_W0neg += 1
            if S.W0 < 0 and not (S.raw_alpha[-1] - S.p_q > 0 or S.p_q > 0):
                topheavymiss += 1
    print(f"genus<={G}: semigroups {nS}; completion region (n|L|<c) {comp}; W<0 {Wneg}; W0<0 {W0neg}; comp&W0<0 {comp_W0neg}")
    # print extreme rows in completion region (largest Gamma etc.)
    rows.sort(reverse=True)
    for r in rows[:15]:
        print("Gamma,q,m,c,e,n,pq,L,d,dq,W0,W =", r)
    # ratio Gamma/(q*pq) etc for completion rows with pq>0
    if rows:
        maxratio = max(Fraction(r[0], r[1]*r[6]) if r[6]>0 else None for r in rows if r[6]>0)
        print("max Gamma/(q p_q) over completion rows with p_q>0:", maxratio)
        # by q
        from collections import Counter
        print("completion rows by q:", Counter(r[1] for r in rows))
    # Check universal identities/inequalities on all semigroups:
    # 1) W0 = q*p_q - Gamma  (should hold identically; verify)
    bad=0
    for g in range(G+1):
        for S in by[g]:
            Gamma = S.c - S.n*S.L_size
            if S.W0 != S.q*S.p_q - Gamma:
                bad+=1
    print("identity W0 = q*p_q - (c-n|L|) violations:", bad)
    # 2) check e >= p_q+1, e >= n, etc
    bad=0
    for g in range(G+1):
        for S in by[g]:
            if not (S.e >= S.p_q + (1 if S.n>0 else 0)): bad+=1
    print("e >= p_q + [n>0] violations:", bad)
    # minimum W and W0 per depth q
    from collections import defaultdict
    minW=defaultdict(lambda: 10**9); minW0=defaultdict(lambda: 10**9)
    for g in range(G+1):
        for S in by[g]:
            minW[S.q]=min(minW[S.q], S.W); minW0[S.q]=min(minW0[S.q], S.W0)
    print("min W by q:", dict(sorted(minW.items())))
    print("min W0 by q:", dict(sorted(minW0.items())))

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 18)
