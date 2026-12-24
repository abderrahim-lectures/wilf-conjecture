#!/usr/bin/env python3
"""Check Prop 3.4 (Eliahou 2024) on all numerical semigroups of genus <= G:
for x,y in S with delta(x),delta(y) defined: delta(x+y)+q+1 >= delta(x)+delta(y) >= delta(x+y)+q-min(rho,1),
and the A*-restricted form for x,y,x+y in A* (used in divset matching bounds).
Exact integer arithmetic."""
import sys
from genus_tree import enumerate_by_genus

def main(G=18):
    by, total = enumerate_by_genus(G, verbose=False)
    bad = 0
    checked_pairs = 0
    checked_A = 0
    for g in range(G + 1):
        for S in by[g]:
            if S.q == 0:
                continue  # N
            q, rho, eps = S.q, S.rho, min(S.rho, 1)
            A = set(S.A)
            # test pairs x,y in A* with x+y in A* (worst case delta quotient)
            Apos = [a for a in S.A if a > 0]
            for x in Apos:
                dx = S.delta(x)
                for y in Apos:
                    if y < x:
                        continue
                    s = x + y
                    if s in A:
                        dy, ds = S.delta(y), S.delta(s)
                        checked_A += 1
                        if not (dx + dy >= ds + q - eps):
                            bad += 1
                            print("A*-bad", S.A, x, y, s, dx, dy, ds, q, rho)
            # full Prop 3.4 on x,y in S ∩ [0, c+m)
            vals = [s for s in range(0, S.c + S.m) if S.contains(s)]
            for x in vals:
                dx = S.delta(x)
                for y in vals:
                    s = x + y
                    ds = S.delta(s)  # x+y <= 2(c+m-1), delta still defined
                    dy = S.delta(y)
                    checked_pairs += 1
                    lo = ds + q - eps
                    hi = ds + q + 1
                    if not (lo <= dx + dy <= hi):
                        bad += 1
                        print("bad", S.A, x, y, dx, dy, ds, q, rho)
                        if bad > 5: sys.exit(1)
    print(f"genus<= {G}: {total} semigroups; A* pairs checked {checked_A}; full pairs checked {checked_pairs}; violations {bad}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 18)
