#!/usr/bin/env python3
"""Independent audit of member m3's semimodule claims (Theorem 1-4) using exact ints."""
import sys
from itertools import combinations
from genus_tree import enumerate_by_genus
from ns_ref import ns_from_gens
from semimodule_audit import gap_wilf

def check_genus(G=12):
    by, total = enumerate_by_genus(G, verbose=False)
    bad_formula = 0
    bad_ineq = 0
    bad_class = 0
    n_semi = 0
    n_checked = 0
    for gg in range(G + 1):
        for S in by[gg]:
            n_semi += 1
            if S.m == 1:
                continue
            gaps = [x for x in range(1, S.c) if not S.contains(x)]
            if not gaps:
                continue
            F = gaps[-1]
            G2 = gaps[-2] if len(gaps) >= 2 else None
            g = len(gaps)
            W_F, cD, dD = gap_wilf(S, F)
            if g >= 2:
                exp = G2 + 3 - 2 * g
                if W_F != exp:
                    bad_formula += 1
            else:
                exp = None
            if W_F > 0:
                bad_ineq += 1
            is_eq = (W_F == 0)
            should_eq = (S.m == 2) or (S.A == (0, 4, 5)) or (S.m == 1)
            # <3,4,5> has Apéry (0,4,5)
            if is_eq != should_eq:
                bad_class += 1
                print("class mismatch", S.A, S.m, W_F, should_eq)
            n_checked += 1
    print(f"genus<={G}: semigroups {n_semi}, nontrivial {n_checked}; "
          f"formula W(F)=G+3-2g failures {bad_formula}; W(F)>0 {bad_ineq}; equality-class failures {bad_class}")

def semimodules_of(S):
    """All Gamma-semimodules containing 0, as minimal generator sets (including {0}=Gamma)."""
    gaps = [x for x in range(1, S.c) if not S.contains(x)]
    gapset = set(gaps)
    out = []
    # subsets I of {0} u gaps with pairwise differences gaps
    n = len(gaps)
    for size in range(0, n + 1):
        for comb in combinations(gaps, size):
            I = (0,) + comb
            ok = True
            for a in range(len(I)):
                for b in range(a + 1, len(I)):
                    if (I[b] - I[a]) in gapset:
                        pass
                    else:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                out.append(I)
    return out, gaps

def delta_c_of_I(S, I):
    """Delta = I + S; return c, delta, e(Delta)."""
    def inD(x):
        if x < 0: return False
        for a in I:
            if x >= a and S.contains(x - a):
                return True
        return False
    # find max gap by scan down from c(S)+max(I)+1
    hi = S.c + max(I) + 2
    x = hi
    while inD(x):
        x -= 1
    cD = x + 1
    delta = sum(1 for y in range(cD) if inD(y))
    return cD, delta, len(I)

def check_semimodules(G=8):
    by, total = enumerate_by_genus(G, verbose=False)
    nS = 0
    nD = 0
    bad_c = 0
    bad_W = 0
    bad_class = 0
    exception_A = []
    for gg in range(G + 1):
        for S in by[gg]:
            if S.m == 1:
                continue
            Ilist, gaps = semimodules_of(S)
            if any(len(I) > 3 for I in Ilist):
                pass
            # Theorem 2 check c<=m*delta on all
            for I in Ilist:
                cD, delta, eD = delta_c_of_I(S, I)
                nD += 1
                if not (cD <= S.m * delta):
                    bad_c += 1
                    print("c<=m delta fail", S.A, I, cD, delta)
            # classification: min W(Delta) over proper Delta ; Gamma itself check W>=0
            minW = None
            for I in Ilist:
                if I == (0,):
                    Wval = S.W  # convention W(Gamma)=W_Gamma(e)
                else:
                    cD, delta, eD = delta_c_of_I(S, I)
                    Wval = eD * delta - cD
                if minW is None or Wval < minW:
                    minW = Wval
            is_exc = (S.m == 2) or (S.A == (0, 4, 5))
            if is_exc:
                if minW < 0:
                    bad_class += 1
                    print("exception has negative", S.A, minW)
            else:
                if not (minW < 0):
                    bad_class += 1
                    print("nonexception all >=0", S.A, minW)
                elif len(exception_A) < 10:
                    exception_A.append((S.A, minW))
            nS += 1
    print(f"semimodule enum genus<={G}: semigroups {nS}, semimodules {nD}; "
          f"c<=m*delta failures {bad_c}; classification failures {bad_class}")
    print("sample nonexceptions with minW<0:", exception_A[:5])

def check_examples():
    tests = [([3, 4], None), ([4, 5, 6, 7], None), ([4, 7, 9, 10], None), ([5, 14, 16, 17, 18], None)]
    for gens, _ in tests:
        S = ns_from_gens(gens)
        gaps = [x for x in range(1, S.c) if not S.contains(x)]
        vals = {g: gap_wilf(S, g)[0] for g in gaps}
        print(f"S=<{gens}>: m={S.m} c={S.c} e={S.e} |L|={S.L_size} W={S.W} "
              f"gaps={gaps} minW={min(vals.values())} maxW={max(vals.values())} vals={vals}")
    # <3,4,5> table
    S = ns_from_gens([3, 4, 5])
    Ilist, gaps = semimodules_of(S)
    for I in Ilist:
        cD, delta, eD = delta_c_of_I(S, I)
        Wval = S.W if I == (0,) else eD * delta - cD
        print("<3,4,5> I=", I, "c=", cD, "delta=", delta, "eD=", eD, "W=", Wval)

if __name__ == "__main__":
    check_genus(18)
    check_semimodules(8)
    check_examples()
