#!/usr/bin/env python3
"""Test the Almiron--Moyano-Fernandez gap semimodule Wilf numbers and Bound
Conjecture (Conj 4.9) on all numerical semigroups of genus <= G, exact ints.
For a gap g of Gamma, Delta_{0,g} = Gamma U (g+Gamma), W(g)=2*delta(Delta)-c(Delta).
Bound conjecture: min_g W(g) >= -W_Gamma(e(Gamma)).
Theorem 4.2: max_g W(g) <= W_Gamma(4).
"""
import sys
from collections import defaultdict
from genus_tree import enumerate_by_genus

def gap_wilf(S, g):
    c = S.c
    # gaps of Delta among [0,c)
    gapsD = []
    for x in range(c):
        inG = S.contains(x)
        inSh = (x >= g and S.contains(x - g))
        if not (inG or inSh):
            gapsD.append(x)
    if not gapsD:
        cD = 0
        delta = 0
    else:
        cD = gapsD[-1] + 1
        delta = cD - len(gapsD)
    return 2 * delta - cD, cD, delta

def main(G=18):
    by, total = enumerate_by_genus(G, verbose=False)
    fails = []
    failsT42 = []
    cnt_by_e = defaultdict(int)
    minvals = {}
    for gg in range(G+1):
        for S in by[gg]:
            if S.m == 1:  # N has no gaps
                continue
            gaps = [x for x in range(1, S.c) if not S.contains(x)]
            vals = [gap_wilf(S, g)[0] for g in gaps]
            mn, mx = min(vals), max(vals)
            W = S.W
            We = W
            W4 = 4*S.delta_star - S.q*S.d  # W_Gamma(4) = 4*delta(Gamma)-c(Gamma); delta(Gamma)=|L|-1? careful
            # compute W_Gamma(k)=k*delta(Gamma)-c(Gamma), where delta(Gamma)=|{x in S: x<c}|=S.L_size
            W4 = 4*S.L_size - S.c
            cnt_by_e[S.e] += 1
            if mn < -W:
                fails.append((S.e, S.m, S.c, S.q, W, mn, mx, S.A))
            if mx > W4:
                failsT42.append((S.e, S.m, S.c, W4, mn, mx))
            key = (S.e, S.q)
            if key not in minvals or mn < minvals[key][0]:
                minvals[key] = (mn, mx, -W, S.m, S.c)
    print(f"genus<={G}: {total} semigroups; e distribution {dict(sorted(cnt_by_e.items()))}")
    print("Bound Conjecture (min W(g) >= -W) failures:", len(fails))
    for f in fails[:20]:
        print("  FAIL e,m,c,q,W,min,max,A =", f[:7], "A=", f[7][:12])
    print("Theorem 4.2 (max W(g) <= W_Gamma(4)) failures:", len(failsT42))
    for f in failsT42[:10]:
        print("  T42 FAIL", f)
    # summary worst slack by e
    worst = defaultdict(lambda: (10**9, None))
    for (e,q),(mn,mx,nW,m,c) in minvals.items():
        sl = mn + nW
        if sl < worst[e][0]:
            worst[e] = (sl, (q,m,c,mn,mx,nW))
    print("worst (min W(g)+W) by e:")
    for e in sorted(worst):
        print("  e=",e,"slack",worst[e][0],"at (q,m,c,min,max,-W)=",worst[e][1])

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 18)
