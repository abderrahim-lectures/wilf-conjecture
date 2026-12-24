#!/usr/bin/env python3
"""Enumerate all numerical semigroups of genus <= G via the semigroup tree
(child = S \\ {x} for x a minimal generator >= 2), and verify all identities of ns_ref.NS
on every semigroup. Exact integer arithmetic.
"""
import sys
from ns_ref import NS, ns_from_gens

def apery_of_child(A, x):
    """T = S \ {x}, x minimal generator of S. Return Apery set of T."""
    m = len(A)
    F = max(A) - m  # Frobenius of S
    def inS(s):
        return s >= 0 and s >= A[s % m]
    mT = None
    s = 1
    while True:
        if s != x and inS(s):
            mT = s
            break
        s += 1
    assert mT is not None
    FT = max(F, x)
    AT = [None] * mT
    for r in range(mT):
        s = r
        while True:
            if s != x and inS(s):
                AT[r] = s
                break
            s += mT
        assert AT[r] is not None and AT[r] <= FT + mT
    assert AT[0] == 0
    return tuple(AT)

def enumerate_by_genus(G, verbose=True):
    """Yield (genus, NS) for all numerical semigroups with genus <= G."""
    # root N: A = (0,), genus 0
    cur = [(NS((0,)), 0)]
    all_by_genus = {0: [cur[0][0]]}
    total = 1
    for g in range(0, G + 1):
        if verbose:
            print(f"genus {g}: {len(cur)} semigroups", file=sys.stderr)
        if g == G:
            break
        nxt = []
        for S, _ in cur:
            # semigroup-tree children: T = S \ {x} for x in P(S) with x >= F(S)
            # (then F(T) = x and parent(T) = T U {F(T)} = S)
            F_S = max(S.A) - S.m
            P = S.P
            for x in P:
                if S.m == 1 and x == 1:
                    # child <2,3> = N \ {1}: Apery = (0,3)
                    T = NS((0, 3))
                    nxt.append((T, g + 1))
                    continue
                if x < F_S:
                    continue
                AT = apery_of_child(S.A, x)
                T = NS(AT)
                # genus must increase by exactly 1
                def genus(A):
                    mm = len(A)
                    return (sum(A) // mm) - (mm - 1) // 2 if mm > 1 else 0
                assert genus(T.A) == g + 1, (S.A, x, T.A, genus(T.A), g)
                assert T.m != 0
                nxt.append((T, g + 1))
        # dedupe sanity (tree should have no duplicates)
        seen = set()
        uniq = []
        for T, gg in nxt:
            key = T.A
            if key in seen:
                continue
            seen.add(key)
            uniq.append((T, gg))
        assert len(uniq) == len(nxt), (g, len(uniq), len(nxt))
        cur = uniq
        all_by_genus[g + 1] = [T for T, _ in cur]
        total += len(cur)
    return all_by_genus, total

if __name__ == "__main__":
    G = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    by, total = enumerate_by_genus(G)
    counts = [len(by[g]) for g in range(G + 1)]
    print("counts by genus 0..%d:" % G, counts)
    print("total:", total)
    # verify identities already checked in NS.__init__ for every construction;
    # additionally brute-force check primitives for a sample/all small genus
    checked = 0
    Wneg = 0
    for g in range(G + 1):
        for S in by[g]:
            checked += 1
            if S.W < 0:
                Wneg += 1
            # verify P by brute force when c+m-1 small
            if S.c + S.m <= 400:
                S.verify_primitives()
    print("checked semigroups:", checked, " W<0:", Wneg)
    # summary statistics
    from collections import Counter
    cnt = Counter()
    for g in range(G + 1):
        for S in by[g]:
            cnt[S.q] += 1
    print("depth distribution:", dict(sorted(cnt.items())))
    print("ALL IDENTITIES OK")
