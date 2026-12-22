#!/usr/bin/env python3
"""Exact barrier examples for the sparse large-t program (direction d7, m3).
All arithmetic is exact Python integers; no floats.
"""
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))

def admissible(q, a, b, c):
    if c < 0 or c > q - 1:
        return False
    s0 = a + b - q
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a == q - 1 or b == q - 1):
        return False
    return True

def full_pairs(lam, q):
    mult = Counter(lam); supp = sorted(mult)
    pa = pp = 0; admocc = {c: 0 for c in supp}
    for i, a in enumerate(supp):
        for b in supp[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            any_ok = pos_ok = False
            for c in [0] + supp:
                if admissible(q, a, b, c):
                    any_ok = True
                    if c > 0:
                        pos_ok = True; admocc[c] += occ
            if any_ok: pa += occ
            if pos_ok: pp += occ
    zp = sum(min(mult[c], admocc[c]) for c in supp if admocc[c] > 0)
    return len(lam), pa, pp, zp

# ---------------------------------------------------------------------------
# Barrier 1: non-k2 exact formal B4-survivors persist at t=30 (q<4t+2).
# Read saved smallq_branches outputs for t=30 in this directory.
# ---------------------------------------------------------------------------
counts = {}
for mode in ("k3dh", "k4dh", "k5"):
    fn = os.path.join(HERE, f"logs/sq_t30_{mode}.out")
    if not os.path.exists(fn):
        counts[mode] = None
        continue
    n = 0; qmin = None; qmax = None
    for line in open(fn):
        if "_SURV " in line:
            n += 1
            q = int(line.split("q=")[1].split()[0])
            qmin = q if qmin is None or q < qmin else qmin
            qmax = q if qmax is None or q > qmax else qmax
    counts[mode] = (n, qmin, qmax)
print("Barrier 1 (t=30 non-k2 B4-negative formal survivors):", counts)
assert counts["k4dh"] is not None and counts["k4dh"][0] == 50
assert counts["k3dh"] is not None and counts["k3dh"][0] == 17
assert counts["k5"] is not None and counts["k5"][0] == 4
# all q values are < Q(30)=max(41,122,126)=126 and <4t+2=122? check
for mode in ("k3dh", "k4dh", "k5"):
    n, qmin, qmax = counts[mode]
    assert qmax <= 4 * 30 + 1, (mode, qmax)

# ---------------------------------------------------------------------------
# Barrier 2: closure-failing k=2 dominance-holding formal B4-negative shape
# at t=104, q=42 (q < 3t+2=314 and q < Q(104)=418).
# ---------------------------------------------------------------------------
t, q, A1, A2 = 104, 42, 2, 20
rest = sorted([15, 4, 12, 5, 4, 18, 2, 14, 19, 7, 13, 9, 1, 3], reverse=True)
assert sum(rest) == t + A1 + A2 == 126
assert (q - A1) + (q - A2) + sum(rest) == 2 * q + t
assert max(rest) == 19 <= (q - 2) // 2
assert A2 <= (q + 1) // 2
assert A2 >= 2 * A1 + 3  # dominance-holding
h, pa, pp, zp = full_pairs([q - A1, q - A2] + rest, q)
assert (h, pa, pp, zp) == (16, 17, 15, 14)
# refined B4: B4(m)=min(pa, min(pp,zp)+m-1-h)
z = min(pp, zp)
m0 = max(20, h + 1)
best = None
for m in range(m0, 200):
    B4 = min(pa, z + m - 1 - h)
    Delta = 2 * q + t
    val = m * Delta - B4 * (q + Delta)  # rho=0
    if best is None or val < best[0]:
        best = (val, m, B4)
assert best == (-150, 20, 17), best
# closure fails: q - A1 - A2 - 1 = 19 is not > M=19
assert not ((q - A1 - A2 - 1 > max(rest)) and (q - 2 * A1 - 1 > max(rest)))
assert not (q - A1 - A2 - 1 > max(rest))
assert (q - 2 * A1 - 1 > max(rest))
assert q < 3 * t + 2
print("Barrier 2 exact: t=104 q=42 A=(2,20) rest=", rest,
      "h,pa,pp,zp=", (h, pa, pp, zp), "min_B4_Wbound=", best, "closure fails")

print("ALL BARRIER EXAMPLE CHECKS PASSED")
